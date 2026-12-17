"""Emit a Yosys cell as a call to its Hw.Cells definition.

No cell semantics live here; they are in lean/Hw/Cells.lean. This file only
reads cell_interface.json (made by scripts/gen_interface.py from simlib.v and
Cells.lean) to get parameter and port order, Bool parameters, and whether a
cell takes an X_UNDEF value or an `rfl` width proof.

Call shape: `Hw.Cells.<cell> <params> <inputs> [X_UNDEF] [rfl]`. Missing
parameters take simlib's default. Storage cells also get each edge port's old
value and the current state output.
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

# Memories go through lce/memory.py instead.
MEMORY_CELLS = {"$mem_v2"}


class Sig(Protocol):
    def __call__(self, bits: list[Bit]) -> str: ...

    def oracle(self, cell: Cell, width: int) -> str:
        """Name of the free input that stands for an `x` result of `cell`."""
        ...


@lru_cache(maxsize=1)
def interface() -> dict:
    """simlib's cell table merged with every lib_*.json standard-cell table."""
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
    """Parse a simlib default like `0` or `4'b0000`; None if not an integer."""
    text = text.strip()
    if re.fullmatch(r"-?\d+", text):
        return int(text)
    m = re.fullmatch(r"\d*'([bdh])([0-9a-fA-F_]+)", text)
    if m:
        return int(m.group(2).replace("_", ""), {"b": 2, "d": 10, "h": 16}[m.group(1)])
    return None


def param_values(cell: Cell) -> dict[str, int]:
    """All simlib parameters of the cell as integers, defaults filled in."""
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
    """Evaluate a simlib range bound like `(WIDTH << S_WIDTH)-1`."""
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
    """'buf' or 'inv' for a 1-bit cell whose output is its input or its negation,
    judged from simlib ($pos, $not) or the Liberty function; else None."""
    i = info(cell.type)
    if i is None:
        return None
    ins, outs = inputs(cell.type), outputs(cell.type)
    if len(ins) != 1 or len(outs) != 1:
        return None
    if cell.type in ("$pos", "$not", "$logic_not"):
        # $pos is A, $not is ~A, $logic_not is !A; at 1 bit, !A == ~A.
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
    """'memory', 'flop', 'comb' or 'drop' (no outputs); anything else is refused."""
    if cell.type in MEMORY_CELLS:
        return "memory"
    i = info(cell.type)
    if i is None and not cell.type.startswith("$") and not any(cell.conns.values()):
        # Fill or tap cell: no library entry and no connections.
        return "drop"
    if i is None:
        if not cell.type.startswith("$"):
            raise UnsupportedError(
                f"cell {cell.name} instantiates module {cell.type}; flatten the design first{where(cell.src)}")
        raise UnsupportedError(f"cell {cell.name}: unknown cell type {cell.type} (not in Yosys simlib){where(cell.src)}")
    if not outputs(cell.type):
        return "drop"
    if i["state_ports"] and not i["edge_ports"]:
        # Latches are modeled in Hw.Cells, but simlib's result depends on
        # simulator order when several inputs change at once.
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
    """Check every connection width against simlib's range expression."""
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
    """Parameters in simlib order, Bool ones as `true`/`false`."""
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
    """Hw.Cells call for a storage cell on one event: parameters, inputs (edge
    ports as old then new value), then the current state outputs."""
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


def clock_fires(cell: Cell, edge_old: Sig, edge_new: Sig) -> str:
    """Bool: this event makes an active clock edge for the storage cell (the same
    test the cell's own next-state function applies). Liberty cells carry it as
    `<cell>_fires`; Yosys storage cells clock on `CLK` with `CLK_POLARITY`."""
    i = info(cell.type)
    if i.get("clock_fires"):
        pins = i["clock_pins"]
        args = [f"({ctx(cell.conn(p))})" for p in pins for ctx in (edge_old, edge_new)]
        return f"{i['clock_fires']} {' '.join(args)}"
    if i["edge_ports"][:1] == ["CLK"] and "CLK_POLARITY" in i["bool_params"]:
        pol = "true" if param_values(cell)["CLK_POLARITY"] else "false"
        return f"Hw.Cells.rose {pol} ({edge_old(cell.conn('CLK'))}) ({edge_new(cell.conn('CLK'))})"
    raise UnsupportedError(f"cell {cell.name} ({cell.type}): no clock edge known{where(cell.src)}")


def call(cell: Cell, sig: Sig) -> str:
    """The cell's Hw.Cells call."""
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
    """Projection for output `index` of a `count`-tuple."""
    if count == 1:
        return ""
    return ".2" * index + (".1" if index < count - 1 else "")
