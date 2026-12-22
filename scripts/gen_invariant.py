"""Find and prove an invariant of a generated model.

    python3 scripts/gen_invariant.py MANIFEST --module x.rtl_lean.Rtl --out-module x.lean_tb.Inv.Rtl

1. Random runs of the model propose candidates: constant bits, equal or opposite bits,
   one bit the XOR of two others, and "bit = c while an event input (a reset) is v".
2. Lean tries to prove that every event keeps each candidate.
3. Candidates that fail are dropped and the rest checked again, until all hold.

Output, under --out-root: x/lean_tb/Inv/Rtl.lean (`Inv`, `inv_step`, and `inv_default`
when the all-zero state satisfies it) and x/lean_tb/Inv/Rtl.json (the conjuncts and the
fields they read). With unchanged inputs the previous result is reused.
"""

from __future__ import annotations

import argparse
import hashlib
import json
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))

from lce import proofkit as pk  # noqa: E402
from lce import trace  # noqa: E402


def term(key: tuple) -> str:
    if key[0] == "field":
        return f"s.{key[1]}"
    return f"s.{key[1]}.extractLsb' {key[2]} 1"


def candidates(sig: dict[tuple, int], span: int) -> list[tuple[str, tuple, ...]]:
    """(kind, keys...) relations that hold on the whole trace."""
    full = (1 << span) - 1
    groups: dict[int, list[tuple]] = {}
    for k, v in sorted(sig.items()):
        if k[0] != "mem":
            groups.setdefault(v, []).append(k)
    out: list[tuple] = []
    for v, ks in groups.items():
        if v in (0, full):
            out += [("const", k, 1 if v else 0) for k in ks]
            continue
        out += [("eq", a, b) for a, b in zip(ks, ks[1:])]
    reps = {v: ks[0] for v, ks in groups.items() if v not in (0, full)}
    seen = set()
    for v, a in reps.items():
        b = reps.get(full ^ v)
        if b is not None and (b, a) not in seen:
            seen.add((a, b))
            out.append(("neg", a, b))
    vals = sorted(reps)
    trip = set()
    for x in range(len(vals)):
        for y in range(x + 1, len(vals)):
            c = reps.get(vals[x] ^ vals[y])
            if c is None or not trace.distinctive(vals[x] ^ vals[y], span):
                continue
            key = tuple(sorted((reps[vals[x]], reps[vals[y]], c)))
            if key not in trip:
                trip.add(key)
                out.append(("xor", c, reps[vals[x]], reps[vals[y]]))
    return out


def implications(sig: dict[tuple, int], levels: list[str], valid: int, least: int = 8) -> list[tuple]:
    """Bit `key` is `c` whenever event input `level` is `v`, on every valid state."""
    out: list[tuple] = []
    for lv in levels:
        ls = sig.get(("field", lv))
        if ls is None:
            continue
        for v in (0, 1):
            on = (ls if v else ~ls) & valid
            if bin(on).count("1") < least:
                continue
            for k, b in sorted(sig.items()):
                if k[0] == "mem" or k == ("field", lv):
                    continue
                if b & on == 0:
                    out.append(("imp", ("field", lv), v, k, 0))
                elif b & on == on:
                    out.append(("imp", ("field", lv), v, k, 1))
    return out


def settled(man: dict, steps: int, seeds: list[int]) -> int:
    """Traced states after every clock has toggled twice (a held reset has met an edge)."""
    mask = 0
    for j, sd in enumerate(seeds):
        seen: dict[tuple, int] = {}
        clocks = {(e["port"], e["bit"]) for e in man["events"] if not trace.RESET.search(e["port"])}
        start = steps + 1
        for k, (ev, _) in enumerate(trace.stimulus(man, steps, sd), 1):
            seen[ev] = seen.get(ev, 0) + 1
            if all(seen.get(c, 0) >= 2 for c in clocks):
                start = k
                break
        for t in range(start, steps + 1):
            mask |= 1 << (j * (steps + 1) + t)
    return mask


def at_default(c: tuple, sig: dict[tuple, int]) -> bool:
    """Does the candidate hold in the all-zero state?"""
    bit = lambda k: sig[k] & 1  # noqa: E731
    if c[0] == "imp":
        return bit(c[1]) != c[2] or bit(c[3]) == c[4]
    if c[0] == "const":
        return bit(c[1]) == c[2]
    if c[0] == "eq":
        return bit(c[1]) == bit(c[2])
    if c[0] == "neg":
        return bit(c[1]) != bit(c[2])
    return bit(c[1]) == bit(c[2]) ^ bit(c[3])


def prop(c: tuple) -> str:
    if c[0] == "imp":
        return f"{term(c[1])} = {c[2]}#1 → {term(c[3])} = {c[4]}#1"
    if c[0] == "const":
        return f"{term(c[1])} = {c[2]}#1"
    if c[0] == "eq":
        return f"{term(c[1])} = {term(c[2])}"
    if c[0] == "neg":
        return f"{term(c[1])} = ~~~{term(c[2])}"
    return f"{term(c[1])} = {term(c[2])} ^^^ {term(c[3])}"


def main() -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument("manifest")
    ap.add_argument("--module", required=True, help="the model, e.g. x.rtl_lean.Rtl")
    ap.add_argument("--out-module", required=True, help="e.g. x.lean_tb.Inv.Rtl")
    ap.add_argument("--out-root", default=str(ROOT.parent / "chip_datasets"))
    ap.add_argument("--steps", type=int, default=600)
    ap.add_argument("--runs", type=int, default=4)
    ap.add_argument("--seed", type=int, default=1)
    ap.add_argument("--jobs", type=int, default=2)
    ap.add_argument("--chunk", type=int, default=50, help="lemmas per file (fewer: less memory per file)")
    ap.add_argument("--rounds", type=int, default=10)
    args = ap.parse_args()
    root = Path(args.out_root)
    man = json.loads(Path(args.manifest).read_text())
    ns, mod = man["namespace"], args.out_module
    work = ROOT / "build" / "invariant" / mod
    pkg = root / Path(*mod.split("."))

    if not pk.build(root, [args.module], work / "logs" / "build.log"):
        print(f"building the library or the model failed; see {work / 'logs' / 'build.log'}")
        return 1
    h = hashlib.sha256(json.dumps([args.module, args.steps, args.runs, args.seed, args.rounds]).encode())
    for f in [Path(args.manifest), Path(__file__), ROOT / "lce" / "trace.py",
              ROOT / "lce" / "proofkit.py"] + pk.sources(root, args.module):
        h.update(f.read_bytes())
    key = h.hexdigest()
    out_json = pkg.with_suffix(".json")
    # Same model and search: keep the stored invariant if Lean still accepts it.
    if pk.REUSE and out_json.exists() and json.loads(out_json.read_text()).get("key") == key:
        steps = [f"{mod}.{p.stem}" for p in sorted(pkg.glob("Step*.lean"))]
        logs = work / "logs"
        if pk.compile_module(root, f"{mod}.Base", logs / "Base.log") \
                and all(pk.compile_module(root, m, logs / f"{m.split('.')[-1]}.log") for m in steps) \
                and pk.compile_module(root, mod, logs / "Inv.log"):
            n = len(json.loads(out_json.read_text())["conjuncts"])
            print(f"{mod}: invariant of {n} conjuncts, unchanged inputs; reused")
            return 0
        print(f"{mod}: stored invariant no longer checks; searching again", flush=True)

    seeds = [args.seed + k for k in range(args.runs)]
    tr = trace.run_many([(args.module, man)], root, work / "trace", args.steps, seeds, free=True)[0]
    span = (args.steps + 1) * args.runs
    sig = trace.signatures(tr, man)
    levels = [e["name"] for e in man["events"]]
    cands = candidates(sig, span) + implications(sig, levels, settled(man, args.steps, seeds))
    fields = [{c[j][1] for j in range(1, len(c)) if isinstance(c[j], tuple)} for c in cands]
    events = [e["name"] for e in man["events"]]
    mpath = pk.module_path(root, args.module)
    cone, direct, nexts = pk.cones(mpath), pk.onrefs(mpath), man.get("nexts", {})
    reads = {(k, ev): set().union(*(pk.after_event(f, ev, nexts, cone, direct) for f in fields[k]))
             for k in range(len(cands)) for ev in events}
    print(f"{len(cands)} candidates from {span} traced states "
          f"({sum(c[0] == 'const' for c in cands)} constant, {sum(c[0] == 'eq' for c in cands)} equal, "
          f"{sum(c[0] == 'neg' for c in cands)} opposite, {sum(c[0] == 'xor' for c in cands)} xor, "
          f"{sum(c[0] == 'imp' for c in cands)} implied by an event level)", flush=True)

    pkg.mkdir(parents=True, exist_ok=True)
    head = pk.OPTIONS + ["", f"namespace {mod}", "open Hw", ""]
    B = [f"import {args.module}"] + pk.IMPORTS + ["", "/-! Invariant candidates proposed from value traces. -/", ""] + head
    B += [f"def p{k} (s : {ns}.State) : Prop := {prop(c)}" for k, c in enumerate(cands)]
    B += ["", f"end {mod}", ""]
    (pkg / "Base.lean").write_text("\n".join(B), encoding="utf-8", newline="\n")
    if not pk.compile_module(root, f"{mod}.Base", work / "logs" / "Base.log"):
        print(f"Base does not compile; see {work / 'logs' / 'Base.log'}")
        return 1

    def hyps(k: int, ev: str, active: set[int]) -> list[int]:
        r = reads[(k, ev)]
        return sorted({k} | {j for j in active if fields[j] & r})

    def lemma(k: int, ev: str, hs: list[int]) -> list[str]:
        unf = [f"{ns}.step", f"{ns}.on_{ev}"] + [f"{ns}.{nexts[ev][f]}" for f in sorted(fields[k])
                                                 if nexts.get(ev, {}).get(f)]
        args_ = " ".join(f"(h{j} : p{j} s)" for j in hs)
        ps = ", ".join(f"p{j}" for j in sorted(set(hs) | {k}))
        return [f"theorem s{k}_{ev} (s : {ns}.State) (i : {ns}.Input) {args_} : p{k} ({ns}.step s .{ev} i) := by",
                f"  try simp only [{ps}, {', '.join(unf)}, Hw.pmux_eq] at *",
                f"  try simp (config := {{ decide := true }}) only [{pk.HW_SIMP.format(more='')}] at *",
                "  try simp only [Hw.Mem.getElem_eq_at, Hw.Mem.getElem_fin_eq_at] at *",
                "  all_goals bv_decide (config := { timeout := 300 })", ""]

    active = set(range(len(cands)))
    proved: dict[tuple[int, str], list[int]] = {}
    todo = [(k, ev) for k in sorted(active) for ev in events]
    for rnd in range(1, args.rounds + 1):
        todo = [(k, ev) for k, ev in todo if k in active]
        if not todo:
            break
        chunks = [todo[j:j + args.chunk] for j in range(0, len(todo), args.chunk)]
        mods, where = [], {}
        for c, part in enumerate(chunks):
            name = f"R{rnd}_{c}"
            L = [f"import {mod}.Base", ""] + head
            for k, ev in part:
                where[(name, len(L) + 1)] = (k, ev)
                L += lemma(k, ev, hyps(k, ev, active))
            L += [f"end {mod}", ""]
            (pkg / f"{name}.lean").write_text("\n".join(L), encoding="utf-8", newline="\n")
            mods.append(f"{mod}.{name}")
        pk.compile_all(root, mods, work / "logs", args.jobs)
        failed = set()
        for m in mods:
            name = m.split(".")[-1]
            starts = sorted(ln for (n, ln) in where if n == name)
            for e in pk.error_lines(work / "logs" / f"{name}.log", f"{name}.lean"):
                first = max((ln for ln in starts if ln <= e), default=None)
                if first is not None:
                    failed.add(where[(name, first)])
        for k, ev in todo:
            if (k, ev) not in failed:
                proved[(k, ev)] = hyps(k, ev, active)
        dropped = {k for k, _ in failed}
        active -= dropped
        print(f"round {rnd}: {len(todo)} lemmas, {len(failed)} failed, {len(dropped)} candidates dropped, "
              f"{len(active)} left", flush=True)
        todo = [kv for kv, hs in proved.items() if kv[0] in active and set(hs) & dropped]
        for kv in todo:
            proved.pop(kv, None)
    else:
        if todo:
            print(f"stopped after {args.rounds} rounds with {len(todo)} lemmas unchecked")
            return 1

    # Final files: each surviving lemma once, from the round that proved it.
    for old in pkg.glob("*.lean"):
        if old.name != "Base.lean":
            old.unlink()
    keep = sorted(active)
    final = [(k, ev) for k in keep for ev in events]
    chunks = [final[j:j + args.chunk] for j in range(0, len(final), args.chunk)]
    mods = []
    for c, part in enumerate(chunks):
        L = [f"import {mod}.Base", ""] + head
        for k, ev in part:
            L += lemma(k, ev, proved[(k, ev)])
        L += [f"end {mod}", ""]
        (pkg / f"Step{c}.lean").write_text("\n".join(L), encoding="utf-8", newline="\n")
        mods.append(f"{mod}.Step{c}")
    T = [f"import {mod}.Base"] + [f"import {m}" for m in mods] + [""] + head
    T += ["/-- The invariant: every candidate whose step lemmas hold. -/",
          f"structure Inv (s : {ns}.State) : Prop where"]
    T += [f"  c{k} : p{k} s" for k in keep] or ["  triv : True"]
    T += ["", "/-- Every event keeps the invariant. -/",
          f"theorem inv_step (s : {ns}.State) (e : {ns}.Event) (i : {ns}.Input) (h : Inv s) :",
          f"    Inv ({ns}.step s e i) := by", "  cases e with"]
    for ev in events:
        parts = ", ".join(f"s{k}_{ev} s i " + " ".join(f"h.c{j}" for j in proved[(k, ev)]) for k in keep)
        T.append(f"  | {ev} => exact ⟨{parts}⟩" if keep else f"  | {ev} => exact ⟨trivial⟩")
    if all(at_default(cands[k], sig) for k in keep):
        T += ["", "/-- The all-zero state, where every traced run starts, satisfies it. -/",
              f"theorem inv_default : Inv (default : {ns}.State) :=",
              "  ⟨" + ", ".join(f"by unfold p{k}; decide" for k in keep) + "⟩" if keep else "  ⟨trivial⟩"]
    T += ["", f"end {mod}", "", f"#print axioms {mod}.inv_step", ""]
    pkg.with_suffix(".lean").write_text("\n".join(T), encoding="utf-8", newline="\n")
    ok = all(pk.compile_all(root, mods, work / "logs", args.jobs).values())
    ok = ok and pk.compile_module(root, mod, work / "logs" / "Inv.log")
    pkg.with_suffix(".json").write_text(json.dumps(
        {"namespace": mod, "model": ns, "key": key, "conjuncts": [{"name": f"c{k}", "fields": sorted(fields[k]),
                                                       "prop": prop(cands[k])} for k in keep]}, indent=1))
    print(f"{mod}: invariant of {len(keep)} conjuncts over {len(set().union(*(fields[k] for k in keep))) if keep else 0} "
          f"fields; {'checked' if ok else 'FAILED, see ' + str(work / 'logs')}")
    return 0 if ok else 1


if __name__ == "__main__":
    sys.exit(main())
