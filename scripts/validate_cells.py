"""Check lean/Hw/Cells.lean against Yosys's own evaluator and simlib.

    python3 scripts/validate_cells.py [--configs 12] [--vectors 12] [--seed 2026] [cells...]

For each cell with a Hw.Cells definition: draw random and edge-case parameter
sets and input vectors, put one internal Yosys cell per set in an RTLIL module,
and get outputs from Yosys `eval` and from iverilog on simlib.v. Then write
each result as a Lean theorem proved `by decide`. The Lean calls come from
lce.cells.call, so parameter and port order are tested as well. Where Yosys
gives x, the cell must take X_UNDEF and return its bit (checked with X_UNDEF
all 0, all 1 and alternating).

Writes to build/validate/; scripts/validate_cells.sh also runs Lean on it.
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
sys.path.insert(0, str(ROOT))

from lce import cells as lc  # noqa: E402
from lce.netlist import Cell  # noqa: E402

OUT = ROOT / "build" / "validate"
SIMLIB = "/usr/share/yosys/simlib.v"


# ---------------------------------------------------------------- parameter generators

def g_unary(r):
    return {"A_SIGNED": r.randint(0, 1), "A_WIDTH": r.randint(1, 8), "Y_WIDTH": r.randint(1, 8)}


# Only parameter combinations Yosys's cell checker (kernel/rtlil.cc) accepts:
#   bitwise / arithmetic / comparison: A_SIGNED == B_SIGNED
#   $shl $shr $sshl $sshr: B_SIGNED == 0
#   $logic_and $logic_or $shift $shiftx: anything

def g_binary_any(r, bmax=8):
    return {"A_SIGNED": r.randint(0, 1), "B_SIGNED": r.randint(0, 1),
            "A_WIDTH": r.randint(1, 8), "B_WIDTH": r.randint(1, bmax), "Y_WIDTH": r.randint(1, 8)}


def g_binary(r):
    p = g_binary_any(r)
    p["B_SIGNED"] = p["A_SIGNED"]
    return p


def g_shift(r):
    p = g_binary_any(r, bmax=4)
    p["B_SIGNED"] = 0
    return p


def g_shift_signed_b(r):
    return g_binary_any(r, bmax=4)


def g_shiftx(r):  # $shiftx also needs A_SIGNED == 0
    p = g_binary_any(r, bmax=4)
    p["A_SIGNED"] = 0
    return p


def g_slice(r):  # needs OFFSET + Y_WIDTH <= A_WIDTH
    aw = r.randint(1, 8)
    yw = r.randint(1, aw)
    return {"OFFSET": r.randint(0, aw - yw), "A_WIDTH": aw, "Y_WIDTH": yw}


def g_pow(r):
    s = r.randint(0, 1)
    return {"A_SIGNED": s, "B_SIGNED": s, "A_WIDTH": r.randint(1, 6), "B_WIDTH": r.randint(1, 4),
            "Y_WIDTH": r.randint(1, 8)}


def g_width(lo, hi):
    return lambda r: {"WIDTH": r.randint(lo, hi)}


GEN = {
    **{c: g_unary for c in ["$not", "$pos", "$neg", "$reduce_and", "$reduce_or", "$reduce_xor",
                            "$reduce_xnor", "$reduce_bool", "$logic_not"]},
    **{c: g_binary for c in ["$and", "$or", "$xor", "$xnor", "$lt", "$le", "$eq", "$ne", "$ge", "$gt",
                            "$add", "$sub", "$mul", "$div", "$mod", "$divfloor", "$modfloor", "$alu"]},
    **{c: g_binary_any for c in ["$logic_and", "$logic_or"]},
    **{c: g_shift for c in ["$shl", "$shr", "$sshl", "$sshr"]},
    "$shift": g_shift_signed_b,
    "$shiftx": g_shiftx,
    "$pow": g_pow,
    "$fa": g_width(1, 6),
    "$lcu": g_width(1, 6),
    "$mux": g_width(1, 8),
    "$bwmux": g_width(1, 8),
    "$anyseq": g_width(1, 8),
    "$slice": g_slice,
    "$concat": lambda r: {"A_WIDTH": r.randint(1, 6), "B_WIDTH": r.randint(1, 6)},
    "$bmux": lambda r: {"WIDTH": r.randint(1, 4), "S_WIDTH": r.randint(1, 3)},
    "$pmux": lambda r: {"WIDTH": r.randint(1, 4), "S_WIDTH": r.randint(1, 4)},
    "$demux": lambda r: {"WIDTH": r.randint(1, 4), "S_WIDTH": r.randint(1, 3)},
}


def gen_params(cell_type: str, r: random.Random) -> dict:
    if cell_type == "$lut":
        w = r.randint(1, 4)
        return {"WIDTH": w, "LUT": r.getrandbits(2 ** w)}
    if cell_type == "$sop":
        w, d = r.randint(1, 3), r.randint(1, 3)
        return {"WIDTH": w, "DEPTH": d, "TABLE": r.getrandbits(2 * w * d)}
    return GEN[cell_type](r)


# ---------------------------------------------------------------- helpers

def widths(cell_type: str, params: dict) -> dict[str, int]:
    ports = lc.info(cell_type)["ports"]
    return {p["name"]: lc.eval_width_expr(p["msb"], params) - lc.eval_width_expr(p["lsb"], params) + 1 for p in ports}


def vector_value(r: random.Random, w: int, k: int) -> int:
    edges = [0, (1 << w) - 1, 1, 1 << (w - 1), (1 << (w - 1)) - 1]
    return edges[k] if k < len(edges) else r.getrandbits(w)


def bits_lsb(value: int, w: int) -> list[str]:
    return [str((value >> i) & 1) for i in range(w)]


def rtlil_const(value: int, w: int) -> str:
    return f"{w}'" + format(value, f"0{w}b") if w > 0 else "0'"


class ConstSig:
    """`sig` for lce.cells.call: constant bits become Lean literals."""

    def __init__(self) -> None:
        self.x_value = "0"

    def __call__(self, bits: list[str]) -> str:
        return f"0b{''.join(reversed(bits))}#{len(bits)}"

    def oracle(self, cell: Cell, width: int) -> str:
        return self.x_value


def lean_lit(msb_bits: str) -> str:
    return f"0b{msb_bits}#{len(msb_bits)}"


# ---------------------------------------------------------------- per cell type

def run_cell(cell_type: str, n_cfg: int, n_vec: int, r: random.Random) -> dict:
    info = lc.info(cell_type)
    ins, outs = lc.inputs(cell_type), lc.outputs(cell_type)
    cfgs = []
    for _ in range(n_cfg):
        p = gen_params(cell_type, r)
        full = {q["name"]: p.get(q["name"], lc._verilog_int(q["default"])) for q in info["params"]}
        cfgs.append(full)

    # RTLIL: one instance per config, each with its own wires
    lines, port_no = ["module \\t"], 1
    for k, prm in enumerate(cfgs):
        w = widths(cell_type, prm)
        for p in ins + outs:
            d = "input" if p in ins else "output"
            lines.append(f"  wire width {w[p]} {d} {port_no} \\{p}_{k}")
            port_no += 1
    for k, prm in enumerate(cfgs):
        lines.append(f"  cell {cell_type} $u{k}")
        for name, v in prm.items():
            pw = max(32, v.bit_length() + 1) if name in ("LUT", "TABLE") else 32
            lines.append(f"    parameter \\{name} {rtlil_const(v, pw) if name in ('LUT', 'TABLE') else v}")
        for p in ins + outs:
            lines.append(f"    connect \\{p} \\{p}_{k}")
        lines.append("  end")
    lines.append("end")
    d = OUT / cell_type.lstrip("$")
    d.mkdir(parents=True, exist_ok=True)
    (d / "cells.il").write_text("\n".join(lines) + "\n")

    # vectors and the Yosys script
    vecs = []
    script = ["read_rtlil cells.il"]
    for v in range(n_vec):
        vec = {}
        sets, shows = [], []
        for k, prm in enumerate(cfgs):
            w = widths(cell_type, prm)
            for p in ins:
                val = vector_value(r, w[p], v)
                vec[(k, p)] = val
                sets.append(f"-set {p}_{k} {w[p]}'b{format(val, f'0{w[p]}b')}")
            shows += [f"-show {p}_{k}" for p in outs]
        vecs.append(vec)
        script.append("eval " + " ".join(sets + shows))
    (d / "eval.ys").write_text("\n".join(script) + "\n")
    expected_n = n_vec * n_cfg * len(outs)

    # Reference 1: Yosys `eval` on the internal cells.
    proc = subprocess.run(["yosys", "-s", "eval.ys"], cwd=d, capture_output=True, text=True)
    (d / "yosys.log").write_text(proc.stdout + proc.stderr)
    ev = {}
    for name, kk, width, bits in re.findall(r"Eval result: \\(\w+)_(\d+) = (\d+)'([01x]+)\.", proc.stdout):
        ev.setdefault((name, int(kk)), []).append(bits if len(bits) == int(width) else bits * int(width))
    out_text = proc.stdout + proc.stderr
    if "Found error in internal cell" in out_text:  # invalid generated cell
        return {"cell": cell_type, "status": "yosys-rejected-cells", "detail": f"see {d / 'yosys.log'}"}
    eval_ok = sum(len(x) for x in ev.values()) == expected_n
    eval_note = ""
    if not eval_ok:
        m = re.search(r"ERROR: (.*)", out_text) or re.search(r"(Failed to evaluate signal.*)", out_text)
        eval_note = m.group(1).strip() if m else "no results"

    # Reference 2: simlib.v under iverilog.
    tb = ["module tb;"]
    for k, prm in enumerate(cfgs):
        w = widths(cell_type, prm)
        tb += [f"  reg [{w[p] - 1}:0] {p}_{k};" for p in ins] + [f"  wire [{w[p] - 1}:0] {p}_{k};" for p in outs]
        pv = ", ".join(f".{a}({rtlil_const(b, max(32, b.bit_length() + 1)).replace(chr(39), chr(39) + 'b')})"
                       if a in ("LUT", "TABLE") else f".{a}({b})" for a, b in prm.items())
        pc = ", ".join(f".{p}({p}_{k})" for p in ins + outs)
        tb.append(f"  \\{cell_type} #({pv}) u{k} ({pc});")
    tb.append("  initial begin")
    for v, vec in enumerate(vecs):
        for k, prm in enumerate(cfgs):
            w = widths(cell_type, prm)
            tb += [f"    {p}_{k} = {w[p]}'b{format(vec[(k, p)], f'0{w[p]}b')};" for p in ins]
        tb.append("    #1;")
        for k in range(len(cfgs)):
            tb += [f'    $display("R {p} {k} %b", {p}_{k});' for p in outs]
    tb += ["  end", "endmodule"]
    (d / "tb.v").write_text("\n".join(tb) + "\n")
    iv = subprocess.run(f"iverilog -g2012 -DSIMLIB_NOCHECKS -o tb.vvp {SIMLIB} tb.v && vvp -n tb.vvp",
                        shell=True, cwd=d, capture_output=True, text=True)
    (d / "iverilog.log").write_text(iv.stdout + iv.stderr)
    sim = {}
    for name, kk, bits in re.findall(r"^R (\w+) (\d+) ([01xz]+)$", iv.stdout, re.M):
        sim.setdefault((name, int(kk)), []).append(bits)
    if sum(len(x) for x in sim.values()) != expected_n:
        return {"cell": cell_type, "status": "iverilog-failed", "detail": f"see {d / 'iverilog.log'}"}

    # Compare the two references bit by bit.
    cmp = {"agree": 0, "eval_more_defined": 0, "conflict": 0, "eval_missing": 0}
    conflicts = []
    for v in range(n_vec):
        for k in range(n_cfg):
            for port in outs:
                s = sim[(port, k)][v]
                if not eval_ok:
                    cmp["eval_missing"] += len(s)
                    continue
                e = ev[(port, k)][v]
                for sb, eb in zip(s, e):
                    if sb == eb:
                        cmp["agree"] += 1
                    elif sb == "x" and eb in "01":
                        cmp["eval_more_defined"] += 1   # the free input covers eb
                    else:
                        cmp["conflict"] += 1
                        conflicts.append(f"cfg {k} vec {v} {port}: simlib {s} vs eval {e}")

    # Theorems: Hw.Cells equals simlib; x bits equal X_UNDEF bits.
    sig = ConstSig()
    L = ["import Hw.Cells", "set_option maxRecDepth 10000", ""]
    cases, problems = 0, list(conflicts)
    for v, vec in enumerate(vecs):
        for k, prm in enumerate(cfgs):
            w = widths(cell_type, prm)
            for oi, port in enumerate(outs):
                vbits = sim[(port, k)][v]
                width = len(vbits)
                if "z" in vbits:
                    problems.append(f"cfg {k} vec {v} {port}: simlib gives z ({vbits})")
                    continue
                has_x = "x" in vbits
                if has_x and not info["x_undef"]:
                    problems.append(f"cfg {k} vec {v} {port}: simlib gives x ({vbits}) but Hw.Cells has no X_UNDEF")
                    continue
                conns = {p: bits_lsb(vec[(k, p)], w[p]) for p in ins}
                for p in outs:
                    conns[p] = ["0"] * w[p]
                c = Cell(name=f"u{k}", type=cell_type, params=prm, conns=conns, directions={})
                xs = [("0" * width, "0"), ("1" * width, "1"),
                      ("".join("1" if (width - 1 - i) % 2 == 0 else "0" for i in range(width)), "alt")] \
                    if info["x_undef"] else [(None, "-")]
                for xbits, tag in xs:
                    if xbits is not None:
                        sig.x_value = lean_lit(xbits)
                        want = "".join(xb if yb == "x" else yb for yb, xb in zip(vbits, xbits))
                    else:
                        want = vbits
                    expr = lc.call(c, sig)
                    proj = lc.projection(oi, len(outs))
                    lhs = f"({expr}){proj}" if proj else expr
                    params_txt = " ".join(f"{a}={b}" for a, b in prm.items() if a not in ("LUT", "TABLE"))
                    L.append(f"-- cfg {k} ({params_txt}) vec {v} out {port} x={tag}: simlib {width}'{vbits}")
                    L.append(f"theorem c{k}_v{v}_{port}_{tag.replace('-', 'n')} : {lhs} = {lean_lit(want)} := by decide")
                    cases += 1
    (d / "Check.lean").write_text("\n".join(L) + "\n")
    return {"cell": cell_type, "status": "generated", "cases": cases, "problems": problems,
            "compare": cmp, "eval_note": eval_note, "lean": str(d / "Check.lean")}


def main() -> None:
    ap = argparse.ArgumentParser()
    ap.add_argument("cells", nargs="*")
    ap.add_argument("--configs", type=int, default=12)
    ap.add_argument("--vectors", type=int, default=12)
    ap.add_argument("--seed", type=int, default=2026)
    args = ap.parse_args()
    # combinational only; validate_storage.py does storage cells
    todo = args.cells or sorted(c for c, i in lc.interface()["cells"].items()
                                if i["lean"] and not i["state_ports"])
    OUT.mkdir(parents=True, exist_ok=True)
    report = []
    for c in todo:
        r = random.Random(f"{args.seed}:{c}")
        res = run_cell(c, args.configs, args.vectors, r)
        report.append(res)
        extra = f"{res.get('cases', 0)} Lean cases" + (f", {len(res['problems'])} problems" if res.get("problems") else "")
        if "compare" in res:
            m = res["compare"]
            extra += (f" | simlib vs eval bits: {m['agree']} agree, {m['eval_more_defined']} eval-more-defined, "
                      f"{m['conflict']} conflict" +
                      (f", eval unavailable ({res['eval_note'][:70]})" if m["eval_missing"] else ""))
        print(f"{c:13} {res['status']:12} {res.get('detail', extra)}")
        for p in res.get("problems", [])[:5]:
            print(f"    {p}")
    (OUT / "report.json").write_text(json.dumps(report, indent=1))


if __name__ == "__main__":
    main()
