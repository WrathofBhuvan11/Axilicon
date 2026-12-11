"""Validation of the storage cells in lean/Hw/Cells.lean (flip-flops, latches) against simlib.v.

    /usr/bin/python3 scripts/validate_storage.py [--configs 12] [--steps 24] [--seed 2026] [cells...]

For every storage cell that has a Hw.Cells definition (a Lean signature taking the
current `Q`):
  1. Draw random parameter sets ("configs"): width, polarities, reset values.
  2. Simulate simlib.v's own module in iverilog through a random run of events.
     Each event is one of the two kinds the engine's event model uses:
       * an edge-port bit toggles (`CLK`, `ARST`, `ALOAD`, one bit of `SET`/`CLR`),
         every other input held;
       * other inputs of a flip-flop change (data, enables, synchronous resets;
         several at once), every edge port held;
       * for a latch, one bit of one input toggles. (When several latch inputs
         change at once, simlib's result depends on the order in which the
         simulator updates its internal wires, so there is no single answer.)
     `Q` is printed after every event.
  3. Write a Lean file where every event whose starting `Q` is fully defined becomes
     a theorem `Hw.Cells.<cell> <params> <ports before/after> <Q before> = <Q after>
     := by decide`, checked by the kernel. The call is built by the engine's own
     `lce.cells.storage_call`, so the generated interface is tested too.
Outputs go to build/validate_storage/ (scripts/validate_storage.sh runs everything).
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

OUT = ROOT / "build" / "validate_storage"
SIMLIB = "/usr/share/yosys/simlib.v"


def gen_params(cell_type: str, r: random.Random) -> dict:
    """Test data only: a width, random polarities, random reset values."""
    info = lc.info(cell_type)
    w = r.randint(1, 5)
    out = {}
    for p in info["params"]:
        n = p["name"]
        if n == "WIDTH":
            out[n] = w
        elif n in info["bool_params"]:
            out[n] = r.randint(0, 1)
        elif n in ("ARST_VALUE", "SRST_VALUE"):
            out[n] = r.getrandbits(w)
        else:
            raise SystemExit(f"{cell_type}: no generator for parameter {n}")
    return out


def widths(cell_type: str, params: dict) -> dict[str, int]:
    return {p["name"]: lc.eval_width_expr(p["msb"], params) - lc.eval_width_expr(p["lsb"], params) + 1
            for p in lc.info(cell_type)["ports"]}


def lean_lit(msb_bits: str) -> str:
    return f"0b{msb_bits}#{len(msb_bits)}"


class TableSig:
    """`sig` for lce.cells.storage_call: connection bits are names looked up in a table of 0/1 values."""

    def __init__(self, table: dict[str, int]) -> None:
        self.table = table

    def __call__(self, bits: list[str]) -> str:
        return lean_lit("".join(str(self.table[b]) for b in reversed(bits)))

    def oracle(self, cell: Cell, width: int) -> str:
        raise AssertionError("storage cells take no X_UNDEF")


def run_cell(cell_type: str, n_cfg: int, n_steps: int, r: random.Random) -> dict:
    info = lc.info(cell_type)
    ins, outs = lc.inputs(cell_type), lc.outputs(cell_type)
    edge = info["edge_ports"]
    level = [p for p in ins if p not in edge]
    (q,) = info["state_ports"]
    cfgs = [gen_params(cell_type, r) for _ in range(n_cfg)]

    # runs: per config, the input values at time 0 and after each event
    runs = []
    for prm in cfgs:
        w = widths(cell_type, prm)
        cur = {p: r.getrandbits(w[p]) for p in ins}
        seq, kinds = [dict(cur)], []
        for _ in range(n_steps):
            if edge and r.random() < 0.5:
                p = r.choice(edge)
                cur[p] ^= 1 << r.randrange(w[p])
                kinds.append(f"toggle {p}")
            elif not edge:
                # A latch reacts to every input, and when several change at once
                # simlib's result depends on the order the simulator updates its
                # internal wires (a zero-delay race). So one bit changes per event.
                p = r.choice(level)
                cur[p] ^= 1 << r.randrange(w[p])
                kinds.append(f"toggle {p}")
            else:
                ch = [p for p in level if r.random() < 0.6] or [r.choice(level)]
                for p in ch:
                    cur[p] = r.getrandbits(w[p])
                kinds.append("change " + ",".join(ch))
            seq.append(dict(cur))
        runs.append((seq, kinds))

    d = OUT / cell_type.lstrip("$")
    d.mkdir(parents=True, exist_ok=True)
    tb = ["module tb;"]
    for k, prm in enumerate(cfgs):
        w = widths(cell_type, prm)
        tb += [f"  reg [{w[p] - 1}:0] {p}_{k};" for p in ins] + [f"  wire [{w[p] - 1}:0] {p}_{k};" for p in outs]
        pv = ", ".join(f".{a}({b})" for a, b in prm.items())
        pc = ", ".join(f".{p}({p}_{k})" for p in ins + outs)
        tb.append(f"  \\{cell_type} #({pv}) u{k} ({pc});")
    tb.append("  initial begin")
    for t in range(n_steps + 1):
        for k, prm in enumerate(cfgs):
            w = widths(cell_type, prm)
            seq = runs[k][0]
            for p in ins:
                if t == 0 or seq[t][p] != seq[t - 1][p]:
                    tb.append(f"    {p}_{k} = {w[p]}'b{format(seq[t][p], f'0{w[p]}b')};")
        tb.append("    #1;")
        tb += [f'    $display("R {k} {t} %b", {q}_{k});' for k in range(n_cfg)]
    tb += ["  end", "endmodule"]
    (d / "tb.v").write_text("\n".join(tb) + "\n")
    iv = subprocess.run(f"iverilog -g2012 -DSIMLIB_NOCHECKS -o tb.vvp {SIMLIB} tb.v && vvp -n tb.vvp",
                        shell=True, cwd=d, capture_output=True, text=True)
    (d / "iverilog.log").write_text(iv.stdout + iv.stderr)
    sim = {(int(k), int(t)): bits for k, t, bits in re.findall(r"^R (\d+) (\d+) ([01xz]+)$", iv.stdout, re.M)}
    if len(sim) != n_cfg * (n_steps + 1):
        return {"cell": cell_type, "status": "iverilog-failed", "detail": f"see {d / 'iverilog.log'}"}

    L = ["import Hw.Cells", "set_option maxRecDepth 10000", ""]
    cases, skipped, changed, problems = 0, 0, 0, []
    for k, prm in enumerate(cfgs):
        w = widths(cell_type, prm)
        seq, kinds = runs[k]
        conns = {p: [f"{p}.{i}" for i in range(w[p])] for p in ins + outs}
        cell = Cell(name=f"u{k}", type=cell_type, params=prm, conns=conns, directions={})
        for t in range(1, n_steps + 1):
            q0, q1 = sim[(k, t - 1)], sim[(k, t)]
            if re.search("[xz]", q0):
                skipped += 1           # simlib has not defined Q yet (no event has set it)
                continue
            if re.search("[xz]", q1):
                problems.append(f"cfg {k} step {t} ({kinds[t - 1]}): Q went from {q0} to {q1}")
                continue
            before = {f"{p}.{i}": (seq[t - 1][p] >> i) & 1 for p in ins for i in range(w[p])}
            after = {f"{p}.{i}": (seq[t][p] >> i) & 1 for p in ins for i in range(w[p])}
            expr = lc.storage_call(cell, TableSig(after), TableSig(before), TableSig(after), {q: lean_lit(q0)})
            params_txt = " ".join(f"{a}={b}" for a, b in prm.items())
            L.append(f"-- cfg {k} ({params_txt}) step {t}: {kinds[t - 1]}; simlib Q {q0} -> {q1}")
            L.append(f"theorem c{k}_s{t} : {expr} = {lean_lit(q1)} := by decide")
            cases += 1
            changed += q0 != q1
    (d / "Check.lean").write_text("\n".join(L) + "\n")
    return {"cell": cell_type, "status": "generated", "cases": cases, "skipped": skipped,
            "q_changed": changed, "problems": problems, "lean": str(d / "Check.lean")}


def main() -> None:
    ap = argparse.ArgumentParser()
    ap.add_argument("cells", nargs="*")
    ap.add_argument("--configs", type=int, default=12)
    ap.add_argument("--steps", type=int, default=24)
    ap.add_argument("--seed", type=int, default=2026)
    args = ap.parse_args()
    todo = args.cells or sorted(c for c, i in lc.interface()["cells"].items() if i["lean"] and i["state_ports"])
    OUT.mkdir(parents=True, exist_ok=True)
    report = []
    for c in todo:
        res = run_cell(c, args.configs, args.steps, random.Random(f"{args.seed}:{c}"))
        report.append(res)
        extra = (f"{res.get('cases', 0)} Lean cases ({res.get('q_changed', 0)} change Q, "
                 f"{res.get('skipped', 0)} skipped while Q undefined)"
                 + (f", {len(res['problems'])} problems" if res.get("problems") else ""))
        print(f"{c:10} {res['status']:10} {res.get('detail', extra)}")
        for p in res.get("problems", [])[:5]:
            print(f"    {p}")
    (OUT / "report.json").write_text(json.dumps(report, indent=1))


if __name__ == "__main__":
    main()
