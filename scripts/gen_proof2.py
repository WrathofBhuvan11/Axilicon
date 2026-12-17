"""Generate a refinement proof: Proof 2 (G refines R) or Proof 3 (P refines G).

    python3 scripts/gen_proof2.py UPPER_MANIFEST LOWER_MANIFEST --rtl-module x.rtl_lean.Rtl \
        --gates-module x.rtl_lean.Gates --out-module x.lean_tb.Proof2 [--out-root DIR] [--chunks 8]

Output, under --out-root (default ../chip_datasets):
  x/lean_tb/Proof2/Base.lean      the two models, ρ and the input map
  x/lean_tb/Proof2/Cuts<k>.lean   one cut per (event, lower field) and per output
  x/lean_tb/Proof2.lean           the refinement and the run theorem

ρ pairs each lower field with an upper bit, first by name, then by value: both models
run the same random events and bits that always agree are paired. A wrong pair only
makes its cut fail. --drop leaves pairs out; --inv-upper/--inv-lower let the cuts
assume proven invariants.
"""

from __future__ import annotations

import argparse
import json
import re
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))

from lce import proofkit as pk  # noqa: E402
from lce import trace  # noqa: E402


def width(t: str) -> int | None:
    m = re.fullmatch(r"BitVec (\d+)", t)
    return int(m.group(1)) if m else None


def memshape(t: str) -> tuple[int, int] | None:
    m = re.fullmatch(r"Hw\.Mem (\d+) (\d+)", t)
    return (int(m.group(1)), int(m.group(2))) if m else None


def main() -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument("rtl_manifest")
    ap.add_argument("gates_manifest")
    ap.add_argument("--rtl-module", required=True)
    ap.add_argument("--gates-module", required=True)
    ap.add_argument("--out-module", required=True, help="Lean module of the proof, e.g. x.lean_tb.Proof2")
    ap.add_argument("--out-root", default=str(ROOT.parent / "chip_datasets"),
                    help="root of the Lean package the proof belongs to (default: ../chip_datasets)")
    ap.add_argument("--chunks", type=int, default=8)
    ap.add_argument("--trace-steps", type=int, default=600,
                    help="random events run on both models to check and complete ρ by value (0: names only)")
    ap.add_argument("--trace-seed", type=int, default=1)
    ap.add_argument("--trace-runs", type=int, default=4, help="independent random runs, each from reset")
    ap.add_argument("--inv-upper", help="invariant module of the upper model (gen_invariant.py); cuts may assume it")
    ap.add_argument("--inv-lower", help="invariant module of the lower model")
    ap.add_argument("--drop", help="file of lower fields to leave out of ρ, one per line (a failed cut's field)")
    ap.add_argument("--hints", help="JSON: gate field -> [\"bit\", rtl_field, bit] | [\"mem\", rtl_mem, word, bit] "
                    "| [\"field\", rtl_field]. A proposal for ρ where names do not say it (the cuts check it).")
    args = ap.parse_args()
    hints = json.loads(Path(args.hints).read_text()) if args.hints else {}
    R = json.loads(Path(args.rtl_manifest).read_text())
    G = json.loads(Path(args.gates_manifest).read_text())
    rns, gns = R["namespace"], G["namespace"]
    problems = []
    rstate = {s["field"]: s for s in R["state"]}

    def norm(field: str, word, bit: int) -> tuple:
        """An upper-model location: a 1-bit field, a bit of a field, or a memory bit."""
        if word is not None:
            return ("mem", field, word, bit)
        w = width(rstate[field]["type"]) if field in rstate else None
        return ("field", field) if w == 1 else ("bit", field, bit)

    # Gate-vs-gate (Proof 3): pair registers by flop instance name, which place
    # and route keeps.
    rcell = {s["cell"]: f for f, s in rstate.items() if "cell" in s and "shadow" not in s}

    def locate_plain(gf: str, gt: str) -> tuple | None:
        if gf in rstate and rstate[gf]["type"] == gt and "shadow" not in rstate[gf]:
            return ("field", gf) if width(gt) == 1 else ("whole", gf)
        gc = gstate[gf].get("cell")
        if gc in rcell and rstate[rcell[gc]]["type"] == gt:
            return ("field", rcell[gc]) if width(gt) == 1 else ("whole", rcell[gc])
        if gf in hints:
            h_ = hints[gf]
            return (h_[0], h_[1]) + tuple(h_[2:]) if h_[0] != "field" else ("field", h_[1])
        m = re.fullmatch(r"(.+)__(\d+)", gf)
        if m and m.group(1) in rstate and width(gt) == 1 and "shadow" not in rstate[m.group(1)]:
            w = width(rstate[m.group(1)]["type"])
            if w is not None and int(m.group(2)) < w:
                return ("bit", m.group(1), int(m.group(2))) if w > 1 else ("field", m.group(1))
        m = re.fullmatch(r"(.+)_(\d+)__(\d+)", gf)
        if m and m.group(1) in rstate and memshape(rstate[m.group(1)]["type"]):
            n, w = memshape(rstate[m.group(1)]["type"])
            k, j = int(m.group(2)), int(m.group(3))
            if k < n and j < w:
                return ("mem", m.group(1), k, j)
        m = re.fullmatch(r"(.+)_(\d+)", gf)
        if m and m.group(1) in rstate and width(gt) == 1:
            w = width(rstate[m.group(1)]["type"])
            if w is not None and int(m.group(2)) < w:
                return ("bit", m.group(1), int(m.group(2)))
        return None

    gstate = {s["field"]: s for s in G["state"]}
    gloc = {gf: locate_plain(gf, s["type"]) for gf, s in gstate.items() if "shadow" not in s}
    rshadow = {(s["shadow"]["source"], s["shadow"]["event"]): f for f, s in rstate.items() if "shadow" in s}

    # Matching by value: both models run the same random events; a state bit's
    # signature is its value after each event. Name matches that disagree with the
    # trace are dropped, unmatched lower bits take the upper bit with the same
    # signature, and upper bits synthesis merged into one flop are paired with it.
    sig_u = sig_l = None
    stats = {"rejected": 0, "by_value": 0, "merged": 0}
    if args.trace_steps:
        seeds = [args.trace_seed + k for k in range(args.trace_runs)]
        tu, tl = trace.run_many([(args.rtl_module, R), (args.gates_module, G)], Path(args.out_root),
                                ROOT / "build" / "trace" / args.out_module, args.trace_steps, seeds)
        sig_u, sig_l = trace.signatures(tu, R), trace.signatures(tl, G)
        span = (args.trace_steps + 1) * len(seeds)

        def ev_of(st: dict) -> str | None:
            return st["shadow"]["event"] if "shadow" in st else None

        def similar(a: str, b: str) -> int:
            n_ = 0
            while n_ < min(len(a), len(b)) and a[n_] == b[n_]:
                n_ += 1
            return n_

        def by_value(gf: str, upper_event: str | None) -> tuple | None:
            sg = sig_l.get(("field", gf))
            if sg is None or trace.constant(sg, span):
                return None
            cands = [k for k in usig.get(sg, []) if ev_of(rstate[k[1]]) == upper_event]
            if len(cands) > 1 and trace.distinctive(sg, span):
                best = max(similar(k[1], gf) for k in cands)
                cands = [k for k in cands if similar(k[1], gf) == best]
            return cands[0] if len(cands) == 1 else None

        usig: dict[int, list[tuple]] = {}
        for key, v in sig_u.items():
            usig.setdefault(v, []).append(key)
        for gf, loc in list(gloc.items()):
            if loc and loc[0] != "whole" and width(gstate[gf]["type"]) == 1:
                if sig_u.get(loc) != sig_l.get(("field", gf)):
                    gloc[gf] = None
                    stats["rejected"] += 1
        for gf, s in gstate.items():
            if "shadow" not in s and gloc[gf] is None and width(s["type"]) == 1:
                gloc[gf] = by_value(gf, None)
                stats["by_value"] += gloc[gf] is not None

        # Buses: bit k of lower `base_k` sits at bit k - d of an upper field, with one
        # offset d per (base, field) learned from the bits already matched. Bits whose
        # signature is shared or constant are placed by that offset when it agrees.
        bus = re.compile(r"(.+?)_+(\d+)$")
        offsets: dict[tuple[str, str], set[int]] = {}
        for gf, loc in gloc.items():
            m = bus.match(gf)
            if m and loc and loc[0] == "bit":
                offsets.setdefault((m.group(1), loc[1]), set()).add(int(m.group(2)) - loc[2])
        learned = {key: next(iter(d)) for key, d in offsets.items() if len(d) == 1}
        # Registers that differ only in an index (one per slave, say) usually sit at
        # offsets linear in it; two learned members predict the others.
        num = re.compile(r"\d+")
        family: dict[tuple[str, str], dict[int, int]] = {}
        for (base, f), d in learned.items():
            m = num.search(f)
            if m:
                family.setdefault((base, f[:m.start()] + "#" + f[m.end():]), {})[int(m.group())] = d
        for (base, tmpl), pts in family.items():
            if len(pts) < 2:
                continue
            (j0, d0), (j1, d1) = sorted(pts.items())[:2]
            if (d1 - d0) % (j1 - j0):
                continue
            a = (d1 - d0) // (j1 - j0)
            if any(d != d0 + a * (j - j0) for j, d in pts.items()):
                continue
            for f in rstate:
                m = num.search(f)
                if m and f[:m.start()] + "#" + f[m.end():] == tmpl and (base, f) not in learned:
                    learned[(base, f)] = d0 + a * (int(m.group()) - j0)
        for gf, s in gstate.items():
            m = bus.match(gf)
            if "shadow" in s or gloc[gf] is not None or not m or width(s["type"]) != 1:
                continue
            fits = []
            for (base, f), d in learned.items():
                b = int(m.group(2)) - d
                w = width(rstate[f]["type"])
                same = sig_u.get(("bit", f, b)) == sig_l.get(("field", gf))
                if base == m.group(1) and w is not None and 0 <= b < w and same:
                    fits.append(("bit", f, b))
            if len(fits) == 1:
                gloc[gf] = fits[0]
                stats["by_value"] += 1

    def expr(loc: tuple, r: str) -> str:
        if loc[0] in ("field", "whole"):
            return f"({r}).{loc[1]}"
        if loc[0] == "bit":
            return f"({r}).{loc[1]}.extractLsb' {loc[2]} 1"
        return f"(Hw.Mem.at ({r}).{loc[1]} {loc[2]}).extractLsb' {loc[3]} 1"

    pairs, unmatched_g = [], []  # (upper location, lower field)
    for gf, s in gstate.items():
        if "shadow" in s and gf in hints:
            h_ = hints[gf]
            pairs.append(((h_[0], h_[1]) + tuple(h_[2:]), gf))
        elif "shadow" in s:
            src_loc = gloc.get(s["shadow"]["source"])
            rs = rshadow.get((src_loc[1], s["shadow"]["event"])) if src_loc else None
            loc = ((src_loc[0], rs) + tuple(src_loc[2:])) if rs else None
            if sig_u is not None and width(s["type"]) == 1 and loc is None:
                loc = by_value(gf, s["shadow"]["event"])
                stats["by_value"] += loc is not None
            if loc is None:
                unmatched_g.append(gf)
                continue
            pairs.append((loc, gf))
        elif gloc[gf] is None:
            unmatched_g.append(gf)
        else:
            pairs.append((gloc[gf], gf))
    # Synthesis can merge two always-equal RTL bits into one flop (top bit of a
    # binary counter and its Gray code). "__extra__" pairs the second bit too.
    extra = [((e[1], e[2]) + tuple(e[3:]), e[0]) for e in hints.get("__extra__", [])]
    if sig_u is not None:
        done = {p[0] for p in pairs + extra}
        whole = {loc[1] for loc in done if loc[0] == "whole"}
        lower: dict[tuple, list[str]] = {}
        for loc, gf in pairs:
            sg = sig_l.get(("field", gf))
            if sg is not None and trace.distinctive(sg, span):
                lower.setdefault((ev_of(gstate[gf]), sg), []).append(gf)
        for key, v in sorted(sig_u.items()):
            if key in done or key[1] in whole or not trace.distinctive(v, span):
                continue
            gfs = lower.get((ev_of(rstate[key[1]]), v), [])
            gf = gfs[0] if len(gfs) == 1 else None
            if gf:
                extra.append((key, gf))
                stats["merged"] += 1
    pairs += extra
    dropped = set(Path(args.drop).read_text().split()) if args.drop and Path(args.drop).exists() else set()
    tags, seen = [], {}
    for _, gf in pairs:
        seen[gf] = seen.get(gf, 0) + 1
        tags.append(gf if seen[gf] == 1 else f"{gf}_m{seen[gf] - 1}")
    keep_ = [k for k, t in enumerate(tags) if t not in dropped]
    unmatched_g += [pairs[k][1] for k in range(len(pairs)) if k not in keep_ and tags[k] == pairs[k][1]]
    pairs, tags = [pairs[k] for k in keep_], [tags[k] for k in keep_]
    covered = {p[0] for p in pairs}
    unmatched_r = [f for f in rstate if not any(c[1] == f for c in covered)]

    # events, inputs, outputs
    gev = {(e["port"], e["bit"]): e["name"] for e in G["events"]}
    evmap = [(gev[(e["port"], e["bit"])], e["name"]) for e in R["events"] if (e["port"], e["bit"]) in gev]
    if len(evmap) != len(R["events"]) or len(evmap) != len(G["events"]):
        problems.append("the two models have different event inputs")
    gports = {x["port"]: x for x in G["inputs"] if x["kind"] == "port"}
    gmask = {}
    for x in G["inputs"]:
        if x["kind"] == "mask":
            mm = x["mask"]
            rd = gloc.get(mm["reader"]["field"])
            sr = gloc.get(mm["source"])
            if rd and sr:
                gmask[(mm["event"], rd, sr)] = x["field"]
                # a merged flop stands for every upper bit paired with it, as reader and as source
                rds = [rd] + [loc2 for loc2, egf in extra if egf == mm["reader"]["field"]]
                srs = [sr] + [loc2 for loc2, egf in extra if egf == mm["source"]]
                for a in rds:
                    for b in srs:
                        gmask.setdefault((mm["event"], a, b), x["field"])
    in_fields = []
    for x in R["inputs"]:
        if x["kind"] == "port":
            if x["port"] not in gports or gports[x["port"]]["width"] != x["width"]:
                problems.append(f"RTL input {x['port']} has no gate input of the same width")
                continue
            in_fields.append(f"{x['field']} := i.{gports[x['port']]['field']}")
        elif x["kind"] == "x":
            in_fields.append(f"{x['field']} := 0#{x['width']}")
        else:
            mm = x["mask"]
            rd = norm(mm["reader"]["field"], mm["reader"]["word"], mm["reader"]["bit"])
            st = rstate[mm["source"]]["type"]

            def bit(src_loc, mm=mm, rd=rd):
                g = gmask.get((mm["event"], rd, src_loc))
                return f"i.{g}" if g else "1#1"

            if memshape(st):
                n_, w_ = memshape(st)
                words = [" ++ ".join(bit(norm(mm["source"], k, b)) for b in reversed(range(w_))) for k in range(n_)]
                in_fields.append(f"{x['field']} := #v[{', '.join(f'({wd})' for wd in words)}]")
            else:
                w_ = width(st)
                in_fields.append(f"{x['field']} := " + " ++ ".join(bit(norm(mm['source'], None, b))
                                                                   for b in reversed(range(w_))))
    gouts = {o["port"]: o for o in G["outputs"]}
    outs = [(o["field"], gouts[o["port"]]["field"]) for o in R["outputs"] if o["port"] in gouts]
    if len(outs) != len(R["outputs"]):
        problems.append("the two models have different outputs")
    if problems:
        for p in problems:
            print("problem:", p, file=sys.stderr)
        return 2

    mod = args.out_module
    pkg = Path(args.out_root) / Path(*mod.split("."))
    pkg.mkdir(parents=True, exist_ok=True)
    n = len(pairs)
    hs = ", ".join(f"h{k}" for k in range(n))
    head = ["set_option maxRecDepth 100000", "set_option maxHeartbeats 0", "set_option linter.unusedSimpArgs false",
            "set_option linter.unusedVariables false",
            ""]

    # The gate model imports its own cell library (Hw.<library>).
    invs = {}
    for side, m_ in (("u", args.inv_upper), ("l", args.inv_lower)):
        if m_:
            invs[side] = json.loads(pk.module_path(Path(args.out_root), m_).with_suffix(".json").read_text())
    B = [f"import {args.rtl_module}", f"import {args.gates_module}"] + [f"import {v['namespace']}" for v in invs.values()] + [
         "import Hw.Refine", "import Hw.Invariant", "import Hw.CellsUnfold",
         "import Hw.MemProof", "import Hw.PmuxProof", "import Hw.Norm", "import Std.Tactic.BVDecide", "",
         "/-!", f"# Proof 2 for `{gns}` against `{rns}`: models, ρ, input map",
         "", "Generated by `scripts/gen_proof2.py`. ρ is a proposal; the cuts check it.",
         f"* ρ pairs {n} gate state fields.",
         f"* Gate fields left out (no RTL partner found): {len(unmatched_g)}"
         + (f" ({', '.join(unmatched_g[:20])}{', …' if len(unmatched_g) > 20 else ''})" if unmatched_g else ""),
         f"* RTL fields with no gate partner at all: {', '.join(unmatched_r) or 'none'}.", "-/", ""] + head
    B += [f"namespace {mod}", "open Hw", ""]
    for nm, ns in (("R", rns), ("G", gns)):
        B += [f"def {nm} : Model where", f"  State := {ns}.State", f"  Event := {ns}.Event",
              f"  Input := {ns}.Input", f"  Output := {ns}.Output", f"  step := {ns}.step",
              f"  out := {ns}.rtlOut", ""]
    # One named field per pair: a cut reads `h.c<k>` directly, at any size.
    B += ["/-- The state relation, one field per paired gate field (see the header). -/",
          f"structure ρ (r : {rns}.State) (g : {gns}.State) : Prop" + (" where" if pairs else "")]
    B += [f"  c{k} : {expr(loc, 'r')} = g.{gf}" for k, (loc, gf) in enumerate(pairs)] + [""]
    B += ["/-- The witness for the RTL's free values (see the header). -/",
          f"def inMap (_g : {gns}.State) (i : {gns}.Input) : {rns}.Input :=",
          "  { " + ",\n    ".join(in_fields) + " }", "", f"end {mod}", ""]
    pk.write_if_changed(pkg / "Base.lean", "\n".join(B))

    unfold = (f"{rns}.step, {gns}.step, " + ", ".join(f"{rns}.on_{r}, {gns}.on_{g}" for g, r in evmap) +
              f", {rns}.rtlOut, {gns}.rtlOut, inMap, hw_unfold, Hw.Mem.read, Hw.Mem.at_write, Hw.Mem.collide, "
              f"Hw.bypass, Hw.merge, Hw.capture, Hw.track, Hw.trackClk, Hw.Mem.capture, Hw.Mem.track, Hw.Mem.at")
    # With per-field definitions a cut unfolds only the two cones it compares.
    rnx, gnx = R.get("nexts", {}), G.get("nexts", {})
    rodef = {o["field"]: o["def"] for o in R["outputs"] if "def" in o}
    godef = {o["field"]: o["def"] for o in G["outputs"] if "def" in o}

    def tactic(extra: list[str]) -> list[str]:
        ih, inames = inv_haves(None, None)
        more = "".join(f", {x}" for x in extra + inames)
        return ih + [f"  obtain ⟨{hs}⟩ := h",
                f"  try simp only [{unfold}{more}, Hw.pmux_eq] at *",
                f"  try simp (config := {{ decide := true }}) only [{unfold}{more}, Hw.selFrom, Hw.reduceMaxNat, Nat.reduceMul, Vector.getElem_set, Vector.getElem_ofFn, "
                f"Vector.getElem_mk, Hw.Mem.getElem_toNat, Hw.Mem.muxFrom, Nat.reduceAdd, Hw.toNat_eq_lit, Hw.lit_eq_toNat, "
                f"dite_true, dite_false] at *",
                "  try simp only [Hw.Mem.getElem_eq_at, Hw.Mem.getElem_fin_eq_at] at *",
                "  all_goals bv_decide (config := { timeout := 600 })", ""]

    # Cone-local cuts: `show` the goal on the two field definitions, keep only
    # the rho conjuncts (and invariant conjuncts) for fields they read, clear the rest.
    rpath, gpath = pk.module_path(Path(args.out_root), args.rtl_module), pk.module_path(Path(args.out_root), args.gates_module)
    rcone, gcone = pk.cones(rpath), pk.cones(gpath)
    ron, gon = pk.onrefs(rpath), pk.onrefs(gpath)

    def val(loc: tuple, term: str) -> str:
        """`expr` for a location whose value is `term`."""
        if loc[0] in ("field", "whole"):
            return f"({term})"
        if loc[0] == "bit":
            return f"({term}).extractLsb' {loc[2]} 1"
        return f"(Hw.Mem.at ({term}) {loc[2]}).extractLsb' {loc[3]} 1"

    def proj(k: int) -> str:
        return f"h.c{k}"

    hyp = "".join(f" (h{side} : {v['namespace']}.Inv {'r' if side == 'u' else 'g'})" for side, v in invs.items())
    carg = "".join(f" h{side}" for side in invs)

    def inv_haves(rf: set[str] | None, gfs: set[str] | None) -> tuple[list[str], list[str]]:
        """`have`s for the invariant conjuncts that share fields with the cut (all, if None)."""
        lines, names = [], []
        for side, v in invs.items():
            near = rf if side == "u" else gfs
            for c in v["conjuncts"]:
                if near is None or set(c["fields"]) & near:
                    lines.append(f"  have {side}{c['name']} := h{side}.{c['name']}")
                    names.append(f"{v['namespace']}.p{c['name'][1:]}")
        return lines + ([f"  clear{carg}"] if invs else []), names

    def local_tactic(show: str | None, rdef: str | None, gdef: str | None, rf: set[str], gfs: set[str],
                     unf: list[str] = ()) -> list[str]:
        keep = [k for k, (loc, gf) in enumerate(pairs) if loc[1] in rf or gf in gfs]
        ih, inames = inv_haves(rf, gfs)
        extra = ([f"{rns}.{rdef}"] if rdef else []) + ([f"{gns}.{gdef}"] if gdef else []) + list(unf) + inames
        more = "".join(f", {x}" for x in extra)
        lines = [f"  show {show}"] if show else []
        lines += [f"  have h{k} := {proj(k)}" for k in keep] + ih
        lines += ["  clear h",
                  f"  try simp only [inMap{more}, Hw.pmux_eq] at *",
                  f"  try simp (config := {{ decide := true }}) only [inMap, hw_unfold, Hw.selFrom, Hw.reduceMaxNat, Nat.reduceMul, Hw.Mem.read, Hw.Mem.at_write, "
                  f"Hw.Mem.collide, Hw.bypass, Hw.merge, Hw.capture, Hw.track, Hw.trackClk, Hw.Mem.capture, "
                  f"Hw.Mem.track, Bool.false_and, Bool.and_false, Bool.true_and, Bool.and_true, ↓reduceIte, ↓Hw.Mem.read_mux, ↓Hw.Mem.at_trackClk, ↓Hw.Mem.at_ite, ↓Hw.Mem.at_cond, Hw.Mem.at_set, Hw.Mem.at_mk, List.getD_cons_succ, List.getD_cons_zero, Hw.Mem.getElem_eq_at, Hw.Mem.getElem_fin_eq_at, BitVec.toNat_ofNat, Nat.reducePow, "
                  f"Nat.reduceMod{more}, Vector.getElem_set, Vector.getElem_ofFn, "
                  f"Vector.getElem_mk, Hw.Mem.getElem_toNat, Hw.Mem.muxFrom, Nat.reduceAdd, Hw.toNat_eq_lit, Hw.lit_eq_toNat, "
                  f"dite_true, dite_false] at *",
                  "  try simp only [Hw.Mem.getElem_eq_at, Hw.Mem.getElem_fin_eq_at] at *",
                  "  all_goals bv_decide (config := { timeout := 600 })", ""]
        return lines

    local = bool(rcone) and bool(gcone)
    cuts = []
    for gev_name, rev_name in evmap:
        for (loc, gf), tag in zip(pairs, tags):
            lhs = expr(loc, f"{rns}.step r .{rev_name} (inMap g i)")
            extra = []
            rdef = rnx.get(rev_name, {}).get(loc[1])
            gdef = gnx.get(gev_name, {}).get(gf)
            if rdef:
                extra.append(f"{rns}.{rdef}")
            if gdef:
                extra.append(f"{gns}.{gdef}")
            head_ = [f"theorem cut_{gev_name}_{tag} (r : {rns}.State) (g : {gns}.State) (i : {gns}.Input)",
                     f"   {hyp} (h : ρ r g) : {lhs} = ({gns}.step g .{gev_name} i).{gf} := by"]
            if local and rdef in rcone and gdef in gcone:
                show = val(loc, f"{rns}.{rdef} r (inMap g i)") + " = " + f"{gns}.{gdef} g i"
                cuts.append(head_ + local_tactic(show, rdef, gdef, rcone[rdef], gcone[gdef]))
            elif local and rdef is None and gdef is None:
                # No per-field definition: the event sets the field directly or
                # leaves it alone. Unfold step and keep rho for it and what it reads.
                unf = [f"{rns}.step", f"{gns}.step", f"{rns}.on_{rev_name}", f"{gns}.on_{gev_name}"]
                rf = {loc[1]} | ron.get((rev_name, loc[1]), set())
                gfs = {gf} | gon.get((gev_name, gf), set())
                cuts.append(head_ + local_tactic(None, None, None, rf, gfs, unf))
            else:
                cuts.append(head_ + tactic(extra))
    for rf, gf in outs:
        extra = ([f"{rns}.{rodef[rf]}"] if rf in rodef else []) + ([f"{gns}.{godef[gf]}"] if gf in godef else [])
        head_ = [f"theorem out_{rf} (r : {rns}.State) (g : {gns}.State) (i : {gns}.Input){hyp} (h : ρ r g) :",
                 f"    ({rns}.rtlOut r (inMap g i)).{rf} = ({gns}.rtlOut g i).{gf} := by"]
        if local and rf in rodef and gf in godef and rodef[rf] in rcone and godef[gf] in gcone:
            show = f"{rns}.{rodef[rf]} r (inMap g i) = {gns}.{godef[gf]} g i"
            cuts.append(head_ + local_tactic(show, rodef[rf], godef[gf], rcone[rodef[rf]], gcone[godef[gf]]))
        else:
            cuts.append(head_ + tactic(extra))
    k_chunks = max(1, min(args.chunks, len(cuts)))
    for old in pkg.glob("Cuts*.lean"):
        if not old.stem[4:].isdigit() or int(old.stem[4:]) >= k_chunks:
            old.unlink()
    for k in range(k_chunks):
        part = cuts[k::k_chunks]
        C = [f"import {mod}.Base", ""] + head + [f"namespace {mod}", "open Hw", ""]
        for c in part:
            C += c
        C += [f"end {mod}", ""]
        pk.write_if_changed(pkg / f"Cuts{k}.lean", "\n".join(C))

    oeq = " ∧ ".join(f"a.{rf} = b.{gf}" for rf, gf in outs) or "True"
    T = [f"import {mod}.Cuts{k}" for k in range(k_chunks)] + [""] + head + [f"namespace {mod}", "open Hw", "",
         ("def refinesInv : RefinesInv R G where" if invs else "def refines : Refines R G where"),
         "  evMap := fun " + " ".join(f"| .{g} => .{r}" for g, r in evmap),
         "  inMap := inMap",
         f"  outEq := fun a b => {oeq}",
         "  ρ := ρ"]
    if invs:
        for side, nm_ in (("u", "Hi"), ("l", "Lo")):
            if side in invs:
                ins = invs[side]["namespace"]
                T += [f"  inv{nm_} := {ins}.Inv", f"  {nm_.lower()}_inv := fun s e i h => {ins}.inv_step s e i h"]
            else:
                T += [f"  inv{nm_} := fun _ => True", f"  {nm_.lower()}_inv := fun _ _ _ _ => trivial"]
    T += ["  step_ok := by",
          "    intro r g e i" + ("".join(f" h{x}" for x in ("u", "l")) if invs else "") + " h",
          "    cases e with"]
    # match cases by name; constructor order can differ from evmap
    for gev_name, _ in evmap:
        cs = ", ".join(f"cut_{gev_name}_{t} r g i{carg} h" for t in tags)
        T.append(f"    | {gev_name} => exact ⟨{cs}⟩")
    ocs = ", ".join(f"out_{rf} r g i{carg} h" for rf, _ in outs)
    T += ["  out_ok := by", "    intro r g i" + ("".join(f" h{x}" for x in ("u", "l")) if invs else "") + " h",
          f"    exact ⟨{ocs}⟩" if len(outs) > 1 else f"    exact out_{outs[0][0]} r g i{carg} h", ""]
    if invs:
        T += ["/-- The refinement whose relation also carries the invariants. -/",
              "def refines : Refines R G := refinesInv.toRefines", ""]
    T += [
          "/-- Proof 2: every run of the gate model, from a state related to an RTL state, is",
          "matched by an RTL run that stays related, with equal outputs. -/",
          "theorem gates_refine_rtl (sh : R.State) (sl : G.State) (h : refines.ρ sh sl)",
          "    (evs : List (G.Event × G.Input)) (i : G.Input) :",
          "    refines.ρ (R.run sh (refines.lift sl evs)) (G.run sl evs) ∧",
          "    refines.outEq (R.out (R.run sh (refines.lift sl evs)) (refines.inMap (G.run sl evs) i))",
          "      (G.out (G.run sl evs) i) :=",
          "  ⟨refines.run sh sl h evs, refines.run_out sh sl h evs i⟩", "", f"end {mod}", "",
          f"#print axioms {mod}.gates_refine_rtl", ""]
    pk.write_if_changed(pkg.with_suffix(".lean"), "\n".join(T))
    if sig_u is not None:
        print(f"trace: {stats['rejected']} name matches rejected, {stats['by_value']} fields matched by value, "
              f"{stats['merged']} merged upper bits paired")
    print(f"{mod}: ρ pairs {n} fields; {len(cuts)} cuts in {k_chunks} files; "
          f"gate fields unmatched {len(unmatched_g)}; RTL fields with no partner {len(unmatched_r)}")
    return 0


if __name__ == "__main__":
    sys.exit(main())
