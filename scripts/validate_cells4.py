"""Validation of the four-valued cells (lean/Hw/BV4.lean, `Hw.Cells4`) against simlib.v.

    /usr/bin/python3 scripts/validate_cells4.py [--configs 8] [--vectors 12] [--seed 2026] [cells...]

For every cell with a `Hw.Cells4` definition:
  1. Random parameter sets (the same generators as validate_cells.py) and input
     vectors whose bits are 0, 1, X or Z.
  2. simlib.v simulated by iverilog (four-valued) gives the reference outputs.
  3. Lean file: every result is a theorem `Hw.Cells4.<cell> ... = <expected> := by
     decide`, and, for each parameter set, a bridge theorem proved by `bv_decide`
     for *all* values of that width: if 0/1 inputs refine the four-valued inputs,
     the two-valued result (`Hw.Cells`) refines the four-valued result. Cells with
     no two-valued counterpart (`$eqx $nex $bweqx $tribuf`) have no bridge.
Outputs go to build/validate4/ (scripts/validate_cells4.sh runs everything).
"""

from __future__ import annotations

import argparse
import json
import random
import re
import subprocess
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "scripts"))
sys.path.insert(0, str(ROOT))
from lce import cells as lc  # noqa: E402
from lce.netlist import Cell  # noqa: E402
from validate_cells import gen_params as gen2, widths  # noqa: E402

OUT = ROOT / "build" / "validate4"
SIMLIB = "/usr/share/yosys/simlib.v"
BV4_LEAN = ROOT / "lean" / "Hw" / "BV4.lean"

NO_BRIDGE = {"$eqx", "$nex", "$bweqx", "$tribuf"}
# Lean definitions the proofs unfold (everything the four-valued cells and the
# matching two-valued cells are built from).
UNFOLD = ["Hw.BV4.Refines", "Hw.BV4.ofBitVec", "Hw.BV4.allX", "Hw.BV4.allZ", "Hw.BV4.ones", "Hw.BV4.zeros",
          "Hw.BV4.mk01", "Hw.BV4.ext", "Hw.BV4.combine", "Hw.BV4.t1", "Hw.BV4.f1", "Hw.BV4.x1",
          "Hw.BV4.ofBool", "Hw.BV4.bool", "Hw.BV4.truth", "Hw.BV4.not1", "Hw.BV4.and1", "Hw.BV4.or1",
          "Hw.Cells4.cmpArgs", "Hw.Cells4.eqv", "Hw.Cells4.rel", "Hw.Cells4.arith", "Hw.Cells4.shiftBy",
          "Hw.Cells.ext", "Hw.Cells.bool", "Hw.Cells.cmpArgs", "Hw.Cells.parity"]


def cells4() -> list[str]:
    text = BV4_LEAN.read_text(encoding="utf-8")
    ns = text.split("namespace Cells4", 1)[1].split("end Cells4", 1)[0]
    names = re.findall(r"^def (\w+)", ns, re.M)
    helpers = {"cmpArgs", "eqv", "rel", "arith", "shiftBy"}
    return ["$" + n for n in names if n not in helpers]


def gen_params(cell_type: str, r: random.Random) -> dict:
    if cell_type in ("$eqx", "$nex"):
        return gen2("$eq", r)
    if cell_type == "$bweqx":
        return {"WIDTH": r.randint(1, 8)}
    if cell_type == "$tribuf":
        return {"WIDTH": r.randint(1, 8)}
    return gen2(cell_type, r)


def rand4(r: random.Random, w: int, k: int) -> str:
    """MSB-first 4-valued bit string; the first two vectors are 0/1 only."""
    pool = "01" if k < 2 else "0101xz"
    return "".join(r.choice(pool) for _ in range(w))


def lit4(msb: str) -> str:
    w = len(msb)
    val = "".join("1" if c in "1xX" else "0" for c in msb)
    unk = "".join("1" if c in "xXzZ" else "0" for c in msb)
    return f"(⟨0b{val}#{w}, 0b{unk}#{w}⟩ : Hw.BV4 {w})"


class NameSig:
    """`sig` for lce.cells.call: connection bits are names standing for Lean variables."""

    def __call__(self, bits: list[str]) -> str:
        return bits[0].split(".")[0]

    def oracle(self, cell: Cell, width: int) -> str:
        return "xu"


def run_cell(cell_type: str, n_cfg: int, n_vec: int, r: random.Random) -> dict:
    info = lc.info(cell_type)
    ins, outs = lc.inputs(cell_type), lc.outputs(cell_type)
    cfgs = []
    for _ in range(n_cfg):
        p = gen_params(cell_type, r)
        cfgs.append({q["name"]: p.get(q["name"], lc._verilog_int(q["default"])) for q in info["params"]})
    vecs = [[{p: rand4(r, widths(cell_type, prm)[p], v) for p in ins} for prm in cfgs] for v in range(n_vec)]

    d = OUT / cell_type.lstrip("$")
    d.mkdir(parents=True, exist_ok=True)
    tb = ["module tb;"]
    for k, prm in enumerate(cfgs):
        w = widths(cell_type, prm)
        tb += [f"  reg [{w[p] - 1}:0] {p}_{k};" for p in ins] + [f"  wire [{w[p] - 1}:0] {p}_{k};" for p in outs]
        pv = ", ".join(f".{a}({b})" for a, b in prm.items())
        tb.append(f"  \\{cell_type} #({pv}) u{k} ({', '.join(f'.{p}({p}_{k})' for p in ins + outs)});")
    tb.append("  initial begin")
    for v in range(n_vec):
        for k, prm in enumerate(cfgs):
            w = widths(cell_type, prm)
            tb += [f"    {p}_{k} = {w[p]}'b{vecs[v][k][p]};" for p in ins]
        tb.append("    #1;")
        tb += [f'    $display("R {k} {p} %b", {p}_{k});' for k in range(n_cfg) for p in outs]
    tb += ["  end", "endmodule"]
    (d / "tb.v").write_text("\n".join(tb) + "\n")
    iv = subprocess.run(f"iverilog -g2012 -DSIMLIB_NOCHECKS -o tb.vvp {SIMLIB} tb.v && vvp -n tb.vvp",
                        shell=True, cwd=d, capture_output=True, text=True)
    (d / "iverilog.log").write_text(iv.stdout + iv.stderr)
    sim: dict[tuple[int, str], list[str]] = {}
    for kk, p, bits in re.findall(r"^R (\d+) (\w+) ([01xz]+)$", iv.stdout, re.M):
        sim.setdefault((int(kk), p), []).append(bits)
    if sum(len(x) for x in sim.values()) != n_vec * n_cfg * len(outs):
        return {"cell": cell_type, "status": "iverilog-failed"}

    lean4 = f"Hw.Cells4.{cell_type[1:]}"
    lean2 = info["lean"]
    L = ["import Hw.Cells", "import Std.Tactic.BVDecide", BV4_LEAN.read_text(encoding="utf-8").replace("import Hw.Cells\n", ""),
         "set_option maxRecDepth 10000", ""]
    cases, bridges = 0, 0
    for k, prm in enumerate(cfgs):
        c = Cell(name=f"u{k}", type=cell_type, params=prm, conns={p: [p] for p in ins + outs}, directions={})
        pargs = " ".join(("true" if v else "false") if (n.endswith("_SIGNED") or n.endswith("_POLARITY")) else str(v)
                         for n, v in prm.items())  # Bool parameters by simlib name
        w = widths(cell_type, prm)
        for v in range(n_vec):
            args = " ".join(lit4(vecs[v][k][p]) for p in ins)
            want = sim[(k, outs[0])][v]
            L.append(f"theorem c{k}_v{v} : {lean4} {pargs} {args} = {lit4(want)} := by decide")
            cases += 1
        if cell_type not in NO_BRIDGE and lean2:
            two = " ".join(f"{p.lower()}2" for p in ins)
            four = " ".join(f"{p.lower()}4" for p in ins)
            xu = " xu" if info["x_undef"] else ""
            binders = " ".join(f"({p.lower()}2 : BitVec {w[p]}) ({p.lower()}4 : Hw.BV4 {w[p]})" for p in ins)
            hyps = " → ".join(f"Hw.BV4.Refines {p.lower()}2 {p.lower()}4" for p in ins)
            xb = f" (xu : BitVec {w[outs[0]]})" if xu else ""
            obtains = "; ".join(f"obtain ⟨{p.lower()}v, {p.lower()}u⟩ := {p.lower()}4" for p in ins)
            L.append(f"theorem bridge_{k}{xb} {binders} : {hyps} → "
                     f"Hw.BV4.Refines ({lean2} {pargs} {two}{xu}) ({lean4} {pargs} {four}) := by")
            L.append(f"  intros; {obtains}")
            # Unfold by definitional rewriting first, so widths such as `max 2 8` inside
            # types become literals (bv_decide needs literal widths), then unroll loops.
            L.append(f"  dsimp only [{lean2}, {lean4}, {', '.join(UNFOLD)}] at *")
            ws = sorted({w[p] for p in ins + outs})
            for a in ws:
                for b in ws:
                    if True:  # `rw` also reaches widths in implicit arguments (a == b too)
                        L.append(f"  try rw [show (max {a} {b} : Nat) = {max(a, b)} from rfl] at *")
            L.append("  try simp only [List.range_succ, List.range_zero, List.foldl_append, List.foldl_cons, "
                     "List.foldl_nil, List.nil_append, List.cons_append] at *")
            L.append("  bv_decide")
            bridges += 1
    (d / "Check.lean").write_text("\n".join(L) + "\n")
    return {"cell": cell_type, "status": "generated", "cases": cases, "bridges": bridges}


def main() -> None:
    ap = argparse.ArgumentParser()
    ap.add_argument("cells", nargs="*")
    ap.add_argument("--configs", type=int, default=8)
    ap.add_argument("--vectors", type=int, default=12)
    ap.add_argument("--seed", type=int, default=2026)
    ap.add_argument("--lib", help="BV4.lean to test (default lean/Hw/BV4.lean)")
    args = ap.parse_args()
    global BV4_LEAN
    if args.lib:
        BV4_LEAN = Path(args.lib)
    OUT.mkdir(parents=True, exist_ok=True)
    report = []
    for c in args.cells or cells4():
        res = run_cell(c, args.configs, args.vectors, random.Random(f"{args.seed}:{c}"))
        report.append(res)
        print(f"{c:13} {res['status']:10} {res.get('cases', 0)} cases, {res.get('bridges', 0)} bridge theorems")
    (OUT / "report.json").write_text(json.dumps(report, indent=1))


if __name__ == "__main__":
    main()
