"""Generate and check a chip's refinement proofs (Proof 2: G refines R, Proof 3: P refines G).

    python3 scripts/check_proofs.py CHIP [--proofs 2,3] [--jobs 2] [--chunks 8] [--inv] [--fresh]

For each proof:
1. `gen_proof2.py` writes ρ, the cuts and the theorem (`--inv`: invariants first).
2. The cut files are compiled, `--jobs` at a time; files already compiled are skipped.
3. A failed cut's pair is left out of ρ and the proof generated again (`--rounds`).
   Every pair left out is reported.
4. The theorem is checked and its axioms read.

Results are cached in CHIP/lean_tb/ProofN.check.json by a hash of all inputs; `--fresh`
ignores the cache. Logs go to build/check/CHIP/.
"""

from __future__ import annotations

import argparse
import hashlib
import json
import os
import re
import subprocess
import sys
import time
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))

from lce import proofkit as pk  # noqa: E402

LEVELS = {2: ("Rtl", "Gates", "rtl", "gates"), 3: ("Gates", "Routed", "gates", "routed")}


def digest(paths: list[Path], extra: str = "") -> str:
    h = hashlib.sha256(extra.encode())
    for p in sorted(paths):
        if p.is_dir():
            for f in sorted(p.rglob("*.lean")) + sorted(p.rglob("*.py")):
                h.update(f.name.encode() + f.read_bytes())
        elif p.exists():
            h.update(p.name.encode() + p.read_bytes())
    return h.hexdigest()


def failed_cuts(log: Path, src: Path) -> set[str]:
    """Names of the theorems in `src` with an error in `log`."""
    starts = [(k + 1, m.group(1)) for k, line in enumerate(src.read_text(encoding="utf-8").splitlines())
              if (m := re.match(r"theorem (\S+)", line))]
    out = set()
    for e in pk.error_lines(log, src.name):
        name = None
        for ln, nm in starts:
            if ln <= e:
                name = nm
        if name:
            out.add(name)
    return out


def axioms(log: Path) -> str:
    t = log.read_text(encoding="utf-8", errors="replace")
    if "sorryAx" in t:
        return "uses sorry"
    if "depends on axioms" in t:
        return "standard" + (" + bv_decide" if "bv_decide" in t else "")
    return "no axiom report"


def check(chip: str, n: int, args: argparse.Namespace) -> dict:
    root, c = Path(args.root), Path(args.root) / chip
    up, lo, upm, lom = LEVELS[n]
    man_u, man_l = c / "netlist" / f"{chip}_{upm}_manifest.json", c / "netlist" / f"{chip}_{lom}_manifest.json"
    mod_u, mod_l, mod = f"{chip}.rtl_lean.{up}", f"{chip}.rtl_lean.{lo}", f"{chip}.lean_tb.Proof{n}"
    hints = c / "lean_tb" / f"proof{n}_hints.json"
    log = ROOT / "build" / "check" / chip / f"proof{n}"
    log.mkdir(parents=True, exist_ok=True)
    cache = c / "lean_tb" / f"Proof{n}.check.json"
    key = digest([pk.module_path(root, mod_u), pk.module_path(root, mod_l), man_u, man_l, hints,
                  ROOT / "scripts" / "gen_proof2.py", ROOT / "scripts" / "gen_invariant.py", ROOT / "lce",
                  ROOT / "lean" / "Hw"], f"{args.inv}")
    if cache.exists() and not args.fresh:
        old = json.loads(cache.read_text())
        if old.get("key") == key and old.get("status") == "PASS":
            return dict(old, cached=True)
    t0 = time.time()
    py = sys.executable
    inv_args: list[str] = []
    if args.inv:
        for side, m_, man_ in (("upper", mod_u, man_u), ("lower", mod_l, man_l)):
            im = f"{chip}.lean_tb.Inv.{m_.split('.')[-1]}"
            p = subprocess.run([py, str(ROOT / "scripts" / "gen_invariant.py"), str(man_), "--module", m_,
                                "--out-module", im, "--out-root", str(root), "--jobs", str(args.jobs)],
                               capture_output=True, text=True, encoding="utf-8", errors="replace")
            (log / f"inv_{side}.log").write_text(p.stdout + p.stderr, encoding="utf-8")
            if p.returncode == 0:
                inv_args += [f"--inv-{side}", im]
    drop = log / "drop.txt"
    drop.write_text("")
    dropped: list[str] = []
    result = {"proof": n, "chip": chip, "status": "FAIL"}
    for rnd in range(1, args.rounds + 1):
        cmd = [py, str(ROOT / "scripts" / "gen_proof2.py"), str(man_u), str(man_l), "--rtl-module", mod_u,
               "--gates-module", mod_l, "--out-module", mod, "--out-root", str(root), "--chunks", str(args.chunks),
               "--drop", str(drop)] + inv_args + (["--hints", str(hints)] if hints.exists() and args.hints else [])
        p = subprocess.run(cmd, capture_output=True, text=True, encoding="utf-8", errors="replace",
                           env=dict(os.environ, PYTHONIOENCODING="utf8"))
        (log / "gen.log").write_text(p.stdout + p.stderr, encoding="utf-8")
        if p.returncode:
            result["detail"] = f"generator failed, see {log / 'gen.log'}"
            break
        result["rho"] = p.stdout.strip().splitlines()[-1]
        if not pk.compile_module(root, f"{mod}.Base", log / "Base.log"):
            result["detail"] = f"Base failed, see {log / 'Base.log'}"
            break
        pkg = root / Path(*mod.split("."))
        cuts = sorted(pkg.glob("Cuts*.lean"), key=lambda f: int(f.stem[4:]))
        res = pk.compile_all(root, [f"{mod}.{f.stem}" for f in cuts], log, args.jobs)
        bad: set[str] = set()
        for f in cuts:
            if not res[f"{mod}.{f.stem}"]:
                bad |= failed_cuts(log / f"{f.stem}.log", f)
        if any(not ok for ok in res.values()) and not bad:
            oom = any(re.search(r"out of memory|bad_alloc|Stack overflow", (log / f"{f.stem}.log").read_text(
                encoding="utf-8", errors="replace")) for f in cuts if not res[f"{mod}.{f.stem}"])
            result["detail"] = (f"cut files ran out of memory; use fewer --jobs or more --chunks, see {log}"
                                if oom else f"a cut file failed without a theorem error, see {log}")
            break
        if bad:
            # cut names are cut_<event>_<tag>; events are known from the lower manifest
            evs = sorted((e["name"] for e in json.loads(man_l.read_text())["events"]), key=len, reverse=True)
            tags = set()
            for b in bad:
                if b.startswith("cut_"):
                    rest = b[4:]
                    ev = next((e for e in evs if rest.startswith(e + "_")), None)
                    tags.add(rest[len(ev) + 1:] if ev else rest)
                else:
                    tags.add(b)
            outs = sorted(t for t in tags if t.startswith("out_"))
            if outs or rnd == args.rounds:
                result["detail"] = (f"{len(bad)} cuts fail" + (f", including outputs {', '.join(outs[:5])}" if outs else "")
                                    + f"; see {log}")
                result["failed"] = sorted(bad)[:50]
                break
            dropped += sorted(tags)
            drop.write_text("\n".join(dropped) + "\n")
            print(f"  Proof {n} round {rnd}: {len(bad)} cuts fail; leaving {len(tags)} pairs out of ρ and regenerating",
                  flush=True)
            continue
        ok = pk.compile_module(root, mod, log / "theorem.log")
        if ok:
            result.update(status="PASS", axioms=axioms(log / "theorem.log"))
        else:
            result["detail"] = f"theorem failed, see {log / 'theorem.log'}"
        break
    result.update(seconds=round(time.time() - t0), dropped=dropped, key=key, invariants=bool(inv_args))
    cache.write_text(json.dumps(result, indent=1) + "\n")
    return result


def main() -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument("chip")
    ap.add_argument("--proofs", default="2,3")
    ap.add_argument("--root", default=str(ROOT.parent / "chip_datasets"))
    ap.add_argument("--jobs", type=int, default=2)
    ap.add_argument("--chunks", type=int, default=8)
    ap.add_argument("--rounds", type=int, default=3)
    ap.add_argument("--inv", action="store_true", help="find invariants of both models first")
    ap.add_argument("--hints", action="store_true", help="also read lean_tb/proofN_hints.json")
    ap.add_argument("--fresh", action="store_true", help="ignore cached results and compiled files")
    args = ap.parse_args()
    pk.REUSE = not args.fresh
    rc = 0
    for n in (int(x) for x in args.proofs.split(",")):
        r = check(args.chip, n, args)
        tail = (f"{r.get('axioms', '')}; {r['seconds']}s" + (" (cached)" if r.get("cached") else "")
                if r["status"] == "PASS" else r.get("detail", ""))
        print(f"{args.chip} Proof {n}: {r['status']}  {r.get('rho', '')}  {tail}"
              + (f"  [{len(r['dropped'])} pairs left out of ρ]" if r.get("dropped") else ""), flush=True)
        rc |= r["status"] != "PASS"
    return rc


if __name__ == "__main__":
    sys.exit(main())
