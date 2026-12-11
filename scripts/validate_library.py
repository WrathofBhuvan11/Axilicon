"""Validation of a generated standard-cell library (lean/Hw/<library>.lean) against the
PDK's own Verilog cell models.

    /usr/bin/python3 scripts/validate_library.py LIBRARY [--define FUNCTIONAL --define UNIT_DELAY= ...]
        [--steps 48] [--seed 2026] [--chunk 40]

The library table (`lce/lib_<library>.json`, written by gen_liberty.py) names the
PDK's Verilog models (LibreLane's `CELL_VERILOG_MODELS`). They are simulated with
iverilog; the `--define`s pick the models' functional view. The default
(`FUNCTIONAL`, `UNIT_DELAY=`) is the open_pdks convention of the sky130 models.

* Logic cells: every input combination (cells with up to 8 inputs; otherwise 256
  random vectors). Each result is a theorem `Hw.<library>.<cell> ins = outs := by decide`.
* Flip-flops: a random run of events per cell. Each event toggles one event pin
  (clock, clear, preset) with the others held, or changes the data pins with the
  event pins held, as in the engine's event model. From the outputs before and
  after (state recovered through the output functions `IQ` / `IQ_N`), each event
  becomes a theorem `<cell> ... IQ0 = IQ1 := by decide`, plus one per output:
  `<cell>_<pin> IQ1 = <pin>`. Events that start with an undefined output (`x`
  before the first load) are skipped and counted.
The Lean calls are built by the engine's own `lce.cells.call` / `storage_call`.
Outputs go to build/validate_lib/<library>/ (scripts/validate_library.sh runs everything).
"""

from __future__ import annotations

import argparse
import itertools
import json
import random
import re
import shlex
import subprocess
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from lce import cells as lc  # noqa: E402
from lce.netlist import Cell  # noqa: E402


def lit(b: str) -> str:
    return f"{b}#1"


class TableSig:
    def __init__(self, table: dict[str, str]) -> None:
        self.t = table

    def __call__(self, bits: list[str]) -> str:
        return lit(self.t[bits[0]])

    def oracle(self, cell, width):
        raise AssertionError


def vname(c: str) -> str:
    return "u_" + c


def main() -> None:
    ap = argparse.ArgumentParser()
    ap.add_argument("library")
    ap.add_argument("--define", action="append", help="iverilog -D for the cell models (repeatable)")
    ap.add_argument("--steps", type=int, default=48)
    ap.add_argument("--seed", type=int, default=2026)
    ap.add_argument("--chunk", type=int, default=40)
    args = ap.parse_args()
    defines = args.define if args.define is not None else ["FUNCTIONAL", "UNIT_DELAY="]
    T = json.loads((ROOT / "lce" / f"lib_{args.library}.json").read_text())
    table, module = T["cells"], T["module"]
    models = T.get("models") or []
    if not models:
        raise SystemExit(f"lib_{args.library}.json names no Verilog cell models; regenerate with --models "
                         "or from a LibreLane run")
    OUT = ROOT / "build" / "validate_lib" / args.library
    todo = sorted(c for c, e in table.items() if e["status"] == "Lean")
    r = random.Random(args.seed)
    OUT.mkdir(parents=True, exist_ok=True)

    plans = {}  # cell -> (kind, ins, outs, vectors or run)
    tb = ["module tb;"]
    for c in todo:
        e = table[c]
        ins = [p["name"] for p in e["ports"] if p["dir"] == "input"]
        outs = [p["name"] for p in e["ports"] if p["dir"] == "output"]
        tb += [f"  reg {vname(c)}_{p} = 0;" for p in ins] + [f"  wire {vname(c)}_{p};" for p in outs]
        tb.append(f"  {c} {vname(c)} ({', '.join(f'.{p}({vname(c)}_{p})' for p in ins + outs)});")
        if e["edge_ports"]:
            ev, data = e["edge_ports"], [p for p in ins if p not in e["edge_ports"]]
            cur = {p: 0 for p in ins}
            seq, kinds = [dict(cur)], []
            for _ in range(args.steps):
                if not data or r.random() < 0.55:
                    p = r.choice(ev)
                    cur[p] ^= 1
                    kinds.append(f"toggle {p}")
                else:
                    ch = [p for p in data if r.random() < 0.6] or [r.choice(data)]
                    for p in ch:
                        cur[p] = r.getrandbits(1)
                    kinds.append("change " + ",".join(ch))
                seq.append(dict(cur))
            plans[c] = ("ff", ins, outs, (seq, kinds))
        else:
            vecs = [dict(zip(ins, v)) for v in itertools.product([0, 1], repeat=len(ins))] if len(ins) <= 8 else \
                [{p: r.getrandbits(1) for p in ins} for _ in range(256)]
            plans[c] = ("comb", ins, outs, vecs)
    n = max(len(p[3][0]) if p[0] == "ff" else len(p[3]) for p in plans.values())
    tb.append("  initial begin")
    tb.append("    #1;")
    for t in range(n):
        for c, (kind, ins, outs, data) in plans.items():
            rows = data[0] if kind == "ff" else data
            if t >= len(rows):
                continue
            vals = rows[t]
            prev = data[0][t - 1] if kind == "ff" and t > 0 else None
            for p in ins:
                if prev is None or prev[p] != vals[p]:
                    tb.append(f"    {vname(c)}_{p} = {vals[p]};")
        tb.append("    #1;")
        for c, (kind, ins, outs, data) in plans.items():
            if (kind == "ff" and t < len(data[0])) or (kind == "comb" and t < len(data)):
                tb.append(f'    $display("R {c} {t}' + " %b" * len(outs) + '", ' +
                          ", ".join(f"{vname(c)}_{p}" for p in outs) + ");")
    tb += ["  end", "endmodule"]
    (OUT / "tb.v").write_text("\n".join(tb) + "\n")
    dflags = " ".join(shlex.quote(f"-D{d}") for d in defines)
    files = " ".join(shlex.quote(m) for m in models)
    p = subprocess.run(f"iverilog -g2012 {dflags} -o tb.vvp {files} tb.v && vvp -n tb.vvp", shell=True, cwd=OUT,
                       capture_output=True, text=True)
    (OUT / "iverilog.log").write_text(p.stdout + p.stderr)
    sim: dict[tuple[str, int], list[str]] = {}
    for c, t, rest in re.findall(r"^R (\S+) (\d+) (.*)$", p.stdout, re.M):
        sim[(c, int(t))] = rest.split()
    if not sim:
        raise SystemExit(f"simulation produced nothing; see {OUT / 'iverilog.log'}")

    chunks, cur_lines = [], []
    summary = {"library": args.library, "models": models, "defines": defines,
               "comb": 0, "ff_events": 0, "ff_outputs": 0, "skipped_x": 0, "problems": []}
    for idx, (c, (kind, ins, outs, data)) in enumerate(plans.items()):
        e = table[c]
        nm = re.sub(r"\W", "_", c)
        cell = Cell(name=nm, type=c, params={}, conns={q: [q] for q in ins + outs}, directions={})
        if kind == "comb":
            for t, vals in enumerate(data):
                got = sim.get((c, t))
                if got is None or any(g not in "01" for g in got):
                    summary["problems"].append(f"{c} vector {t}: simulation gives {got}")
                    continue
                call = lc.call(cell, TableSig({q: str(vals[q]) for q in ins}))
                want = lit(got[0]) if len(got) == 1 else "(" + ", ".join(lit(g) for g in got) + ")"
                cur_lines.append(f"theorem {nm}_v{t} : {call} = {want} := by decide")
                summary["comb"] += 1
        else:
            seq, kinds = data
            iq, iqn = e["state_iq"]
            src = e["state_output_src"]

            def iq_of(vals: list[str]) -> str | None:
                for o, v in zip(outs, vals):
                    if v not in "01":
                        return None
                    if src[o].strip("() ") == iq:
                        return v
                    if src[o].strip("() ") == iqn:
                        return "1" if v == "0" else "0"
                return None

            for t in range(1, len(seq)):
                s0, s1 = sim.get((c, t - 1)), sim.get((c, t))
                q0 = iq_of(s0) if s0 else None
                q1 = iq_of(s1) if s1 else None
                if q0 is None:
                    summary["skipped_x"] += 1
                    continue
                if q1 is None:
                    summary["problems"].append(f"{c} step {t} ({kinds[t - 1]}): outputs became {s1}")
                    continue
                before = TableSig({q: str(seq[t - 1][q]) for q in ins})
                after = TableSig({q: str(seq[t][q]) for q in ins})
                call = lc.storage_call(cell, after, before, after, {iq: lit(q0)})
                cur_lines.append(f"-- {c} step {t}: {kinds[t - 1]}")
                cur_lines.append(f"theorem {nm}_s{t} : {call} = {lit(q1)} := by decide")
                summary["ff_events"] += 1
                for o, v in zip(outs, s1):
                    cur_lines.append(f"theorem {nm}_s{t}_{o} : {e['state_outputs'][o]} {lit(q1)} = {lit(v)} := by decide")
                    summary["ff_outputs"] += 1
        if (idx + 1) % args.chunk == 0:
            chunks.append(cur_lines)
            cur_lines = []
    if cur_lines:
        chunks.append(cur_lines)
    for old in OUT.glob("Check*.lean"):
        old.unlink()
    for k, lines in enumerate(chunks):
        (OUT / f"Check{k:02d}.lean").write_text("\n".join([f"import {module}", "set_option maxRecDepth 10000", ""]
                                                          + lines) + "\n")
    summary["cells"] = len(plans)
    summary["files"] = len(chunks)
    (OUT / "summary.json").write_text(json.dumps(summary, indent=1))
    print(f"{args.library}: {len(plans)} cells: {summary['comb']} logic cases, {summary['ff_events']} flip-flop events "
          f"(+{summary['ff_outputs']} output checks), {summary['skipped_x']} skipped while undefined, "
          f"{len(summary['problems'])} problems")
    for pr in summary["problems"][:10]:
        print("   ", pr)
    if summary["problems"]:
        sys.exit(1)


if __name__ == "__main__":
    main()
