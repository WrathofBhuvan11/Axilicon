"""Generate Proof 2 (gates refine RTL) for one design: ρ by name, one cut per state bit.

    /usr/bin/python3 scripts/gen_proof2.py RTL_MANIFEST GATES_MANIFEST --rtl-module x.rtl_lean.Rtl \
        --gates-module x.rtl_lean.Gates --out-module x.lean_tb.Proof2 [--out-root DIR] [--chunks 8]

Both models come from the engine (`run_lce.py --manifest`), so they share the shape
`Input / State / Event / step / rtlOut`. Output, for `--out-module x.lean_tb.Proof2`, under
`--out-root` (default `../chip_datasets`, the chips' Lean package): `x/lean_tb/Proof2/Base.lean`
(models, ρ, input map), `x/lean_tb/Proof2/Cuts<k>.lean` (the cut lemmas, split so Lake checks
them in parallel) and `x/lean_tb/Proof2.lean` (the refinement and the run theorem). The
proof's namespace is its module name.

* ρ, proposed by name. Each gate state field is located in the RTL state:
  - the RTL field of the same name and type, else
  - bit j of word k of RTL memory `base`, for a gate field `base_k__j`, else
  - bit k of RTL field `base`, for a gate field `base_k`;
  - a gate shadow (crossing) pairs with the same bit of the RTL shadow of the same
    source and event.
  Unmatched fields are listed and left out. ρ is only a proposal: if it is wrong, a
  cut fails.
* `inMap` (the witness for the RTL's free values): ports by name; `x_...` values the
  gates do not have get 0; each bit of an RTL crossing mask is the gate mask of the
  same event, reading flop and source bit (from the manifests' mask metadata), or 1
  when the gates have no such mask.
* One cut per (event, gate state field) and per output: from ρ-related states, the
  RTL's bit equals the gate's bit. Proof: unfold both models (`hw_unfold`), turn
  memory operations into word-level bit-vector terms (`Hw.MemProof`), `bv_decide`.
"""

from __future__ import annotations

import argparse
import json
import re
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]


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
        """A canonical RTL location: a whole 1-bit field, a bit of a field, or a memory bit."""
        if word is not None:
            return ("mem", field, word, bit)
        w = width(rstate[field]["type"]) if field in rstate else None
        return ("field", field) if w == 1 else ("bit", field, bit)

    # Upper-model register fields by flip-flop instance name (both models gate level:
    # place and route renames nets but keeps instance names).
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

    def expr(loc: tuple, r: str) -> str:
        if loc[0] in ("field", "whole"):
            return f"({r}).{loc[1]}"
        if loc[0] == "bit":
            return f"({r}).{loc[1]}.extractLsb' {loc[2]} 1"
        return f"(Hw.Mem.at ({r}).{loc[1]} {loc[2]}).extractLsb' {loc[3]} 1"

    pairs, unmatched_g = [], []  # (rtl location, gate field)
    for gf, s in gstate.items():
        if "shadow" in s and gf in hints:
            h_ = hints[gf]
            pairs.append(((h_[0], h_[1]) + tuple(h_[2:]), gf))
        elif "shadow" in s:
            src_loc = gloc.get(s["shadow"]["source"])
            rs = rshadow.get((src_loc[1], s["shadow"]["event"])) if src_loc else None
            if rs is None:
                unmatched_g.append(gf)
                continue
            pairs.append(((src_loc[0], rs) + tuple(src_loc[2:]), gf))
        elif gloc[gf] is None:
            unmatched_g.append(gf)
        else:
            pairs.append((gloc[gf], gf))
    # Merged registers: synthesis may keep one flop for two RTL bits that are always equal
    # (the top bit of a binary counter and of its Gray code). "__extra__" relates the second
    # RTL bit to the same gate field; its crossing masks follow (below).
    extra = [((e[1], e[2]) + tuple(e[3:]), e[0]) for e in hints.get("__extra__", [])]
    pairs += extra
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
                for loc2, egf in extra:
                    if egf == mm["source"]:
                        gmask[(mm["event"], rd, loc2)] = x["field"]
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

    # The gate model imports its own standard-cell library (Hw.<library>); nothing PDK-specific here.
    B = [f"import {args.rtl_module}", f"import {args.gates_module}", "import Hw.Refine", "import Hw.CellsUnfold",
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
    conj = " ∧\n  ".join(f"{expr(loc, 'r')} = g.{gf}" for loc, gf in pairs) or "True"
    B += ["/-- The state relation, proposed by name (see the header). -/",
          f"abbrev ρ (r : {rns}.State) (g : {gns}.State) : Prop :=", f"  {conj}", ""]
    B += ["/-- The witness for the RTL's free values (see the header). -/",
          f"def inMap (_g : {gns}.State) (i : {gns}.Input) : {rns}.Input :=",
          "  { " + ",\n    ".join(in_fields) + " }", "", f"end {mod}", ""]
    (pkg / "Base.lean").write_text("\n".join(B), encoding="utf-8", newline="\n")

    unfold = (f"{rns}.step, {gns}.step, " + ", ".join(f"{rns}.on_{r}, {gns}.on_{g}" for g, r in evmap) +
              f", {rns}.rtlOut, {gns}.rtlOut, inMap, hw_unfold, Hw.Mem.read, Hw.Mem.write, Hw.Mem.collide, "
              f"Hw.bypass, Hw.merge, Hw.capture, Hw.track, Hw.trackClk, Hw.Mem.capture, Hw.Mem.track, Hw.Mem.trackClk, Hw.Mem.at")
    # Models emitted with one definition per field (manifest "nexts" / output "def"): a cut
    # unfolds only the two definitions it compares, so it sees only those logic cones.
    rnx, gnx = R.get("nexts", {}), G.get("nexts", {})
    rodef = {o["field"]: o["def"] for o in R["outputs"] if "def" in o}
    godef = {o["field"]: o["def"] for o in G["outputs"] if "def" in o}

    def tactic(extra: list[str]) -> list[str]:
        more = "".join(f", {x}" for x in extra)
        return [f"  obtain ⟨{hs}⟩ := h" if n > 1 else "  have h0 := h",
                f"  try simp only [{unfold}{more}, Hw.pmux_eq] at *",
                f"  try simp (config := {{ decide := true }}) only [{unfold}{more}, Hw.selFrom, Hw.reduceMaxNat, Nat.reduceMul, Vector.getElem_set, Vector.getElem_ofFn, "
                f"Vector.getElem_mk, Hw.Mem.getElem_toNat, Hw.Mem.muxFrom, Nat.reduceAdd, Hw.toNat_eq_lit, Hw.lit_eq_toNat, "
                f"dite_true, dite_false] at *",
                "  try simp only [Hw.Mem.getElem_eq_at, Hw.Mem.getElem_fin_eq_at] at *",
                "  all_goals bv_decide (config := { timeout := 600 })", ""]

    # Cone-local cuts. A cut compares two per-field definitions; it needs only the ρ facts
    # about the fields those two definitions read. Each cut first restates its goal on the
    # two definitions (`show`, a definitional step: no `step`/`on_<event>` unfolding), then
    # takes just those conjuncts of ρ and clears the rest, so neither `simp` nor `bv_decide`
    # sees the other fields.
    def model_path(module: str) -> Path:
        return Path(args.out_root) / Path(*module.split(".")).with_suffix(".lean")

    def cones(module: str) -> dict[str, set[str]]:
        out: dict[str, set[str]] = {}
        name, body = None, []
        p = model_path(module)
        if not p.exists():
            return out
        for line in p.read_text(encoding="utf-8").splitlines() + ["def __end"]:
            if line.startswith(("def ", "/--", "end ", "theorem ", "abbrev ", "structure ", "inductive ")):
                if name is not None:
                    out[name] = set(re.findall(r"\bs\.([A-Za-z_][A-Za-z0-9_']*)", "\n".join(body)))
                m = re.match(r"def (\S+) \(s : State\)", line)
                name, body = (m.group(1) if m else None), []
            elif name is not None:
                body.append(line)
        return out

    rcone, gcone = cones(args.rtl_module), cones(args.gates_module)

    def val(loc: tuple, term: str) -> str:
        """`expr` for a location whose field value is `term`."""
        if loc[0] in ("field", "whole"):
            return f"({term})"
        if loc[0] == "bit":
            return f"({term}).extractLsb' {loc[2]} 1"
        return f"(Hw.Mem.at ({term}) {loc[2]}).extractLsb' {loc[3]} 1"

    def proj(k: int) -> str:
        return "h" + ".2" * k + (".1" if k < n - 1 else "")

    def local_tactic(show: str | None, rdef: str | None, gdef: str | None, rf: set[str], gfs: set[str],
                     unf: list[str] = ()) -> list[str]:
        keep = [k for k, (loc, gf) in enumerate(pairs) if loc[1] in rf or gf in gfs]
        extra = ([f"{rns}.{rdef}"] if rdef else []) + ([f"{gns}.{gdef}"] if gdef else []) + list(unf)
        more = "".join(f", {x}" for x in extra)
        lines = [f"  show {show}"] if show else []
        lines += [f"  have h{k} := {proj(k)}" for k in keep]
        lines += ["  clear h",
                  f"  try simp only [inMap{more}, Hw.pmux_eq] at *",
                  f"  try simp (config := {{ decide := true }}) only [inMap, hw_unfold, Hw.selFrom, Hw.reduceMaxNat, Nat.reduceMul, Hw.Mem.read, Hw.Mem.write, "
                  f"Hw.Mem.collide, Hw.bypass, Hw.merge, Hw.capture, Hw.track, Hw.trackClk, Hw.Mem.capture, "
                  f"Hw.Mem.track, Hw.Mem.trackClk, Bool.false_and, Bool.and_false, Bool.true_and, Bool.and_true, ↓reduceIte, Hw.Mem.at_ite, Hw.Mem.at_cond, Hw.Mem.at_set, Hw.Mem.at_mk, List.getD_cons_succ, List.getD_cons_zero, Hw.Mem.getElem_eq_at, Hw.Mem.getElem_fin_eq_at, BitVec.toNat_ofNat, Nat.reducePow, "
                  f"Nat.reduceMod{more}, Vector.getElem_set, Vector.getElem_ofFn, "
                  f"Vector.getElem_mk, Hw.Mem.getElem_toNat, Hw.Mem.muxFrom, Nat.reduceAdd, Hw.toNat_eq_lit, Hw.lit_eq_toNat, "
                  f"dite_true, dite_false] at *",
                  "  try simp only [Hw.Mem.getElem_eq_at, Hw.Mem.getElem_fin_eq_at] at *",
                  "  all_goals bv_decide (config := { timeout := 600 })", ""]
        return lines

    local = bool(rcone) and bool(gcone)
    cuts = []
    for gev_name, rev_name in evmap:
        for loc, gf in pairs:
            lhs = expr(loc, f"{rns}.step r .{rev_name} (inMap g i)")
            extra = []
            rdef = rnx.get(rev_name, {}).get(loc[1])
            gdef = gnx.get(gev_name, {}).get(gf)
            if rdef:
                extra.append(f"{rns}.{rdef}")
            if gdef:
                extra.append(f"{gns}.{gdef}")
            head_ = [f"theorem cut_{gev_name}_{gf} (r : {rns}.State) (g : {gns}.State) (i : {gns}.Input)",
                     f"    (h : ρ r g) : {lhs} = ({gns}.step g .{gev_name} i).{gf} := by"]
            if local and rdef in rcone and gdef in gcone:
                show = val(loc, f"{rns}.{rdef} r (inMap g i)") + " = " + f"{gns}.{gdef} g i"
                cuts.append(head_ + local_tactic(show, rdef, gdef, rcone[rdef], gcone[gdef]))
            elif local and rdef is None and gdef is None:
                # A field with no per-field definition (an event input's own level, toggled by
                # its event): unfold the step itself; only this field's ρ fact is needed.
                unf = [f"{rns}.step", f"{gns}.step", f"{rns}.on_{rev_name}", f"{gns}.on_{gev_name}"]
                cuts.append(head_ + local_tactic(None, None, None, {loc[1]}, {gf}, unf))
            else:
                cuts.append(head_ + tactic(extra))
    for rf, gf in outs:
        extra = ([f"{rns}.{rodef[rf]}"] if rf in rodef else []) + ([f"{gns}.{godef[gf]}"] if gf in godef else [])
        head_ = [f"theorem out_{rf} (r : {rns}.State) (g : {gns}.State) (i : {gns}.Input) (h : ρ r g) :",
                 f"    ({rns}.rtlOut r (inMap g i)).{rf} = ({gns}.rtlOut g i).{gf} := by"]
        if local and rf in rodef and gf in godef and rodef[rf] in rcone and godef[gf] in gcone:
            show = f"{rns}.{rodef[rf]} r (inMap g i) = {gns}.{godef[gf]} g i"
            cuts.append(head_ + local_tactic(show, rodef[rf], godef[gf], rcone[rodef[rf]], gcone[godef[gf]]))
        else:
            cuts.append(head_ + tactic(extra))
    k_chunks = max(1, min(args.chunks, len(cuts)))
    for old in pkg.glob("Cuts*.lean"):
        old.unlink()
    for k in range(k_chunks):
        part = cuts[k::k_chunks]
        C = [f"import {mod}.Base", ""] + head + [f"namespace {mod}", "open Hw", ""]
        for c in part:
            C += c
        C += [f"end {mod}", ""]
        (pkg / f"Cuts{k}.lean").write_text("\n".join(C), encoding="utf-8", newline="\n")

    oeq = " ∧ ".join(f"a.{rf} = b.{gf}" for rf, gf in outs) or "True"
    T = [f"import {mod}.Cuts{k}" for k in range(k_chunks)] + [""] + head + [f"namespace {mod}", "open Hw", "",
         "def refines : Refines R G where",
         "  evMap := fun " + " ".join(f"| .{g} => .{r}" for g, r in evmap),
         "  inMap := inMap",
         f"  outEq := fun a b => {oeq}",
         "  ρ := ρ",
         "  step_ok := by",
         "    intro r g e i h",
         "    cases e"]
    for gev_name, _ in evmap:
        cs = ", ".join(f"cut_{gev_name}_{gf} r g i h" for _, gf in pairs)
        T.append(f"    · exact ⟨{cs}⟩" if n > 1 else f"    · exact cut_{gev_name}_{pairs[0][1]} r g i h")
    ocs = ", ".join(f"out_{rf} r g i h" for rf, _ in outs)
    T += ["  out_ok := by", "    intro r g i h",
          f"    exact ⟨{ocs}⟩" if len(outs) > 1 else f"    exact out_{outs[0][0]} r g i h", "",
          "/-- Proof 2: every run of the gate model, from a state related to an RTL state, is",
          "matched by an RTL run that stays related, with equal outputs. -/",
          "theorem gates_refine_rtl (sh : R.State) (sl : G.State) (h : ρ sh sl)",
          "    (evs : List (G.Event × G.Input)) (i : G.Input) :",
          "    ρ (R.run sh (refines.lift sl evs)) (G.run sl evs) ∧",
          "    refines.outEq (R.out (R.run sh (refines.lift sl evs)) (refines.inMap (G.run sl evs) i))",
          "      (G.out (G.run sl evs) i) :=",
          "  ⟨refines.run sh sl h evs, refines.run_out sh sl h evs i⟩", "", f"end {mod}", "",
          f"#print axioms {mod}.gates_refine_rtl", ""]
    pkg.with_suffix(".lean").write_text("\n".join(T), encoding="utf-8", newline="\n")
    print(f"{mod}: ρ pairs {n} fields; {len(cuts)} cuts in {k_chunks} files; "
          f"gate fields unmatched {len(unmatched_g)}; RTL fields with no partner {len(unmatched_r)}")
    return 0


if __name__ == "__main__":
    sys.exit(main())
