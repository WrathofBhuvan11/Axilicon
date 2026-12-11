"""Structural cell emission: a Yosys cell becomes a call to its `Hw.Cells` definition.

There are no cell semantics in this file. Everything it knows about a cell
comes from `cell_interface.json`, which `scripts/gen_interface.py` generates
mechanically from Yosys's `simlib.v` (parameters, ports, width expressions) and
from `lean/Hw/Cells.lean` (which cells have a definition, and whether it takes a
free `X_UNDEF` value or an equality proof). What a cell *does* is defined once,
in Lean, by `Hw.Cells`.

A call is: `Hw.Cells.<cell> <parameters in simlib order> <input ports in simlib
port order> [X_UNDEF] [rfl]`. Parameters whose Lean type is `Bool` (listed in
the interface) are written `true`/`false`, all others as numbers; a parameter
missing from the netlist takes simlib's default. A storage cell's call
(`storage_call`) also passes each edge port's value before the event and the
current value of its state output, as its Lean signature says.
"""

from __future__ import annotations

import ast
import json
import re
from functools import lru_cache
from pathlib import Path
from typing import Protocol

from .errors import NetlistError, UnsupportedError, where
from .netlist import Bit, Cell

# Memories are mapped by lce/memory.py and Hw/Mem.lean, not by a Hw.Cells call.
MEMORY_CELLS = {"$mem_v2"}


class Sig(Protocol):
    def __call__(self, bits: list[Bit]) -> str: ...

    def oracle(self, cell: Cell, width: int) -> str:
        """Lean name of a fresh unconstrained input standing for an `x` result of `cell`."""
        ...


@lru_cache(maxsize=1)
def interface() -> dict:
    """The Yosys cell table (`cell_interface.json`, from simlib) merged with every
    standard-cell table (`lib_*.json`, generated from Liberty by gen_liberty.py)."""
    here = Path(__file__).parent
    doc = json.loads((here / "cell_interface.json").read_text(encoding="utf-8"))
    for lib in sorted(here.glob("lib_*.json")):
        extra = json.loads(lib.read_text(encoding="utf-8"))
        for name, c in extra["cells"].items():
            doc["cells"].setdefault(name, c)
    return doc


def info(cell_type: str) -> dict | None:
    return interface()["cells"].get(cell_type)


def _verilog_int(text: str) -> int | None:
    """A simlib parameter default such as `0`, `1'b1`, `4'b0000`; None if not an integer."""
    text = text.strip()
    if re.fullmatch(r"-?\d+", text):
        return int(text)
    m = re.fullmatch(r"\d*'([bdh])([0-9a-fA-F_]+)", text)
    if m:
        return int(m.group(2).replace("_", ""), {"b": 2, "d": 10, "h": 16}[m.group(1)])
    return None


def param_values(cell: Cell) -> dict[str, int]:
    """Every simlib parameter of the cell, as an integer (netlist value or simlib default)."""
    out = {}
    for p in info(cell.type)["params"]:
        raw = cell.params.get(p["name"])
        value = raw if raw is not None else _verilog_int(p["default"])
        if not isinstance(value, int):
            raise UnsupportedError(
                f"cell {cell.name} ({cell.type}): parameter {p['name']} is not a defined integer: {value!r}{where(cell.src)}")
        out[p["name"]] = value
    return out


_ALLOWED = (ast.Expression, ast.BinOp, ast.UnaryOp, ast.Constant, ast.Name, ast.Load,
            ast.Add, ast.Sub, ast.Mult, ast.LShift, ast.RShift, ast.USub)


def eval_width_expr(expr: str, params: dict[str, int]) -> int:
    """Evaluate a simlib range bound like `(WIDTH << S_WIDTH)-1` (integers only)."""
    tree = ast.parse(expr.replace("<<", " << ").replace(">>", " >> "), mode="eval")
    for node in ast.walk(tree):
        if not isinstance(node, _ALLOWED):
            raise NetlistError(f"cannot evaluate simlib width expression {expr!r}")
    return int(eval(compile(tree, "<simlib width>", "eval"), {"__builtins__": {}}, dict(params)))


def port_width(cell: Cell, port: dict, params: dict[str, int]) -> int:
    return eval_width_expr(port["msb"], params) - eval_width_expr(port["lsb"], params) + 1


def inputs(cell_type: str) -> list[str]:
    return [p["name"] for p in info(cell_type)["ports"] if p["dir"] == "input"]


def outputs(cell_type: str) -> list[str]:
    return [p["name"] for p in info(cell_type)["ports"] if p["dir"] == "output"]


def buffer_kind(cell: Cell) -> str | None:
    """'buf' or 'inv' when the cell's single output is exactly its single input or the
    negation of it, 1 bit wide; otherwise None. Decided from the cell's documented
    function only: simlib `$pos`/`$not`, or the Liberty `function` of a library cell."""
    i = info(cell.type)
    if i is None:
        return None
    ins, outs = inputs(cell.type), outputs(cell.type)
    if len(ins) != 1 or len(outs) != 1:
        return None
    if cell.type in ("$pos", "$not", "$logic_not"):
        # simlib: $pos Y = A, $not Y = ~A, $logic_not Y = !A. At 1 bit in and out,
        # !A and ~A are the same function, so a 1-bit $logic_not is an inverter.
        pv = param_values(cell)
        if pv.get("A_WIDTH") != 1 or pv.get("Y_WIDTH") != 1:
            return None
        return "buf" if cell.type == "$pos" else "inv"
    f = i.get("functions", {}).get(outs[0])
    if f is None:
        return None
    g = re.sub(r"\s+", "", f)
    while len(g) > 2 and g[0] == "(" and g[-1] == ")":
        g = g[1:-1]
    a = ins[0]
    if g == a:
        return "buf"
    if g in (f"!{a}", f"{a}'", f"!({a})", f"({a})'"):
        return "inv"
    return None


def classify(cell: Cell) -> str:
    """'memory', 'flop' (edge-triggered storage cell), 'comb' (combinational Hw.Cells
    definition) or 'drop' (no outputs); otherwise refuse."""
    if cell.type in MEMORY_CELLS:
        return "memory"
    i = info(cell.type)
    if i is None and not cell.type.startswith("$") and not any(cell.conns.values()):
        # A physical-only cell (fill, tap) that no cell library describes and that
        # connects to no net: it can neither read nor drive a signal.
        return "drop"
    if i is None:
        if not cell.type.startswith("$"):
            raise UnsupportedError(
                f"cell {cell.name} instantiates module {cell.type}; flatten the design first{where(cell.src)}")
        raise UnsupportedError(f"cell {cell.name}: unknown cell type {cell.type} (not in Yosys simlib){where(cell.src)}")
    if not outputs(cell.type):
        return "drop"
    if i["state_ports"] and not i["edge_ports"]:
        # A latch (`always @*`): transcribed in Hw.Cells and validated, but it reacts
        # to every input change and feeds back into logic, and when several of its
        # inputs change at once simlib's result depends on simulator order.
        note = f" ({i['note']})" if i["note"] else ""
        raise UnsupportedError(
            f"cell {cell.name}: {cell.type} is refused: a latch needs combinational feedback, "
            f"which the event model does not place [CELLS.md: {i['status']}]{note}{where(cell.src)}")
    if i["state_ports"]:
        check_widths(cell)
        return "flop"
    if i["lean"] is None:
        status = i["status"]
        what = "not modelled yet" if status == "Later" else "refused"
        note = f" ({i['note']})" if i["note"] else ""
        raise UnsupportedError(
            f"cell {cell.name}: {cell.type} is {what} [CELLS.md: {status}]{note}{where(cell.src)}")
    check_widths(cell)
    req = i["requires_equal"]
    if req:
        pv = param_values(cell)
        if pv[req[0]] != pv[req[1]]:
            raise UnsupportedError(
                f"cell {cell.name}: {cell.type} with {req[0]}={pv[req[0]]}, {req[1]}={pv[req[1]]} is refused "
                f"[CELLS.md: {i['status']}] ({i['note']}){where(cell.src)}")
    return "comb"


def check_widths(cell: Cell) -> None:
    """Every connection must have the width simlib's range expression gives."""
    pv = param_values(cell)
    for port in info(cell.type)["ports"]:
        want = port_width(cell, port, pv)
        got = len(cell.conn(port["name"]))
        if got != want:
            raise UnsupportedError(
                f"cell {cell.name} ({cell.type}): port {port['name']} is {got} bits, expected {want}{where(cell.src)}")


def output_widths(cell: Cell) -> dict[str, int]:
    pv = param_values(cell)
    return {p["name"]: port_width(cell, p, pv) for p in info(cell.type)["ports"] if p["dir"] == "output"}


def param_args(cell: Cell) -> list[str]:
    """Parameters in simlib order: `true`/`false` where the Lean type is Bool, else numbers."""
    i = info(cell.type)
    pv = param_values(cell)
    args = []
    for p in i["params"]:
        v = pv[p["name"]]
        if p["name"] in i["bool_params"]:
            if v not in (0, 1):
                raise UnsupportedError(f"cell {cell.name}: {p['name']}={v} is not 0 or 1{where(cell.src)}")
            args.append("true" if v else "false")
        else:
            args.append(str(v))
    return args


def storage_call(cell: Cell, sig: Sig, edge_old: Sig, edge_new: Sig, state: dict[str, str]) -> str:
    """A storage cell's Hw.Cells call for one event: parameters, then each input port
    in simlib order (an edge port as its value before the event, `edge_old`, then
    after, `edge_new`; any other port through `sig`), then the current value of
    each state output (`state[port]`)."""
    i = info(cell.type)
    check_widths(cell)
    args = param_args(cell)
    for name in inputs(cell.type):
        if name in i["edge_ports"]:
            args.append(f"({edge_old(cell.conn(name))})")
            args.append(f"({edge_new(cell.conn(name))})")
        else:
            args.append(f"({sig(cell.conn(name))})")
    args += [f"({state[name]})" for name in i["state_ports"]]
    return f"{i['lean']} {' '.join(args)}"


def call(cell: Cell, sig: Sig) -> str:
    """The Lean expression for the cell: its Hw.Cells definition applied to parameters and inputs."""
    i = info(cell.type)
    args = param_args(cell)
    args += [f"({sig(cell.conn(name))})" for name in inputs(cell.type)]
    if i["x_undef"]:
        out_w = output_widths(cell)
        args.append(sig.oracle(cell, out_w[outputs(cell.type)[0]]))
    if i["requires_equal"]:
        args.append("rfl")
    return f"{i['lean']} {' '.join(args)}"


def projection(index: int, count: int) -> str:
    """Lean projection for output `index` of a cell returning a `count`-tuple."""
    if count == 1:
        return ""
    return ".2" * index + (".1" if index < count - 1 else "")
