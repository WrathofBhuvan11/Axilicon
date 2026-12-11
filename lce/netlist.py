"""Read a Yosys JSON netlist (`write_json`) into simple Python objects.

Yosys numbers every single-bit net with an integer. A port or cell
connection is a list of those bit ids, least significant bit first. A bit
can also be a constant string: "0", "1", "x" or "z".
"""

from __future__ import annotations

import json
from dataclasses import dataclass, field
from pathlib import Path

from .errors import NetlistError, UnsupportedError

Bit = int | str  # net id, or a constant "0" / "1" / "x" / "z"


def param_value(raw) -> int | str:
    """Yosys writes integer parameters as binary strings ("0000...0100").

    With `write_json -compat-int` they are JSON numbers instead. Real string
    parameters are returned unchanged.
    """
    if isinstance(raw, int):
        return raw
    if isinstance(raw, str) and raw and set(raw) <= {"0", "1"}:
        return int(raw, 2)
    return raw


@dataclass
class Port:
    name: str
    direction: str  # "input" | "output" | "inout"
    bits: list[Bit]


@dataclass
class Cell:
    name: str
    type: str
    params: dict[str, int | str]
    conns: dict[str, list[Bit]]
    directions: dict[str, str]
    src: str | None = None

    def p(self, key: str) -> int:
        """An integer parameter. A missing one is a netlist error."""
        if key not in self.params:
            raise NetlistError(f"cell {self.name} ({self.type}) has no parameter {key}")
        value = self.params[key]
        if not isinstance(value, int):
            raise NetlistError(f"cell {self.name}: parameter {key} is not an integer: {value!r}")
        return value

    def conn(self, port: str) -> list[Bit]:
        if port not in self.conns:
            raise NetlistError(f"cell {self.name} ({self.type}) has no connection {port}")
        return self.conns[port]


@dataclass
class NetName:
    name: str
    bits: list[Bit]
    hidden: bool
    src: str | None = None


@dataclass
class Module:
    name: str
    ports: dict[str, Port] = field(default_factory=dict)
    cells: dict[str, Cell] = field(default_factory=dict)
    netnames: dict[str, NetName] = field(default_factory=dict)


def summary(mod: Module) -> str:
    """A short size report: cell count by type, ports, distinct clock nets."""
    counts: dict[str, int] = {}
    for c in mod.cells.values():
        counts[c.type] = counts.get(c.type, 0) + 1
    clocks = {tuple(c.conns["CLK"]) for c in mod.cells.values() if "CLK" in c.conns}
    ins = sum(1 for p in mod.ports.values() if p.direction == "input")
    outs = sum(1 for p in mod.ports.values() if p.direction == "output")
    by_type = "  ".join(f"{t}:{n}" for t, n in sorted(counts.items(), key=lambda kv: (-kv[1], kv[0])))
    return (
        f"stats: module {mod.name}: cells: {len(mod.cells)}, inputs: {ins}, outputs: {outs}, "
        f"clock nets: {len(clocks)}\n"
        f"stats: {by_type}"
    )


def load(path: str | Path, top: str | None = None) -> Module:
    """Load one module from a Yosys JSON file.

    If the file holds several modules, `top` must name one. The design must be
    flattened first (Yosys `flatten`); a cell that instantiates another module
    is rejected later by the cell rules.
    """
    data = json.loads(Path(path).read_text(encoding="utf-8-sig"))  # tolerate a BOM
    modules = data.get("modules")
    if not isinstance(modules, dict) or not modules:
        raise NetlistError(f"{path}: no 'modules' found; is this a Yosys write_json file?")

    if top is None:
        if len(modules) != 1:
            names = ", ".join(sorted(modules))
            raise NetlistError(f"{path} has several modules ({names}); pass --top")
        top = next(iter(modules))
    if top not in modules:
        raise NetlistError(f"{path}: module {top!r} not found")
    raw = modules[top]

    mod = Module(name=top)
    for pname, p in raw.get("ports", {}).items():
        if p["direction"] not in ("input", "output"):
            raise UnsupportedError(f"port {pname}: direction {p['direction']!r} is not supported")
        mod.ports[pname] = Port(pname, p["direction"], list(p["bits"]))

    for cname, c in raw.get("cells", {}).items():
        mod.cells[cname] = Cell(
            name=cname,
            type=c["type"],
            params={k: param_value(v) for k, v in c.get("parameters", {}).items()},
            conns={k: list(v) for k, v in c.get("connections", {}).items()},
            directions=dict(c.get("port_directions", {})),
            src=c.get("attributes", {}).get("src"),
        )

    for nname, n in raw.get("netnames", {}).items():
        mod.netnames[nname] = NetName(
            name=nname,
            bits=list(n["bits"]),
            hidden=bool(n.get("hide_name", 0)),
            src=n.get("attributes", {}).get("src"),
        )
    return mod
