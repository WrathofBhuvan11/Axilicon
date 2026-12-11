"""The $mem_v2 rule: one Yosys memory cell -> one `Hw.Mem n w` State field.

Semantics are copied from the `$mem_v2` model in Yosys's `simlib.v` (as listed
in the Yosys cell documentation). Golden rule: nothing is chosen by the engine.
Where simlib and the Yosys docs disagree, or where neither defines the result,
the engine either uses a free input (`x_...`) or refuses the memory.

What simlib defines, and how it maps:

* Combinational read port (RD_CLK_ENABLE=0): RD_DATA = word at RD_ADDR of the
  current contents. RD_EN has no effect.
* Clocked read port (RD_CLK_ENABLE=1): a State field. On the edge with RD_EN=1
  it takes the old word at RD_ADDR; otherwise it holds.
  - RD_TRANSPARENCY_MASK bit (i*WR_PORTS + j): a same-edge write by port j to
    the same address shows through, for the bits write port j enables.
  - RD_COLLISION_X_MASK bit (i*WR_PORTS + j): those bits are x -> free input.
* Write port: on its clock edge (WR_CLK_POLARITY), bit b of word WR_ADDR takes WR_DATA[b] where
  WR_EN[b] = 1. Ports are applied in index order.
* Two write ports, same edge, same address and bit: simlib lets the later port
  win; the docs call it undefined unless a priority is given. A free input
  covers both readings.
* Wide (continuation) ports: simlib treats every port as an independent
  word access at its own address, and so does this rule.
* INIT: not used; State may start in any value.

Refused (fail-closed), because the result would be undefined or the sources
disagree: OFFSET != 0; any address that could be out of range; read-port
ARST/SRST not tied to 0; unclocked ports or constant clocks; a nonzero
WR_PRIORITY_MASK (its bit layout is not documented and simlib ignores it); a
read port marked both transparent and collision-x for the same write port.
"""

from __future__ import annotations

from dataclasses import dataclass, field

from .errors import NetlistError, UnsupportedError, where
from .netlist import Bit, Cell


@dataclass
class RdPort:
    idx: int
    clocked: bool
    addr: list[Bit]
    data: list[Bit]
    en: list[Bit]
    clk: Bit | None
    pol: bool = True  # clock polarity: True = rising edge
    transparent: list[bool] = field(default_factory=list)  # per write port
    collision_x: list[bool] = field(default_factory=list)  # per write port


@dataclass
class WrPort:
    idx: int
    addr: list[Bit]
    data: list[Bit]
    en: list[Bit]
    clk: Bit
    pol: bool = True  # clock polarity: True = rising edge


@dataclass
class MemSpec:
    cell: Cell
    memid: str
    size: int
    width: int
    rd: list[RdPort]
    wr: list[WrPort]

    @property
    def clock_bits(self) -> set[Bit]:
        return {p.clk for p in self.wr} | {p.clk for p in self.rd if p.clocked}


def _bit(cell: Cell, key: str, i: int) -> int:
    """Bit i (LSB = 0) of an integer parameter; an x anywhere in it is refused."""
    raw = cell.params.get(key, 0)
    if not isinstance(raw, int):
        raise UnsupportedError(f"memory {cell.name}: parameter {key} contains undefined bits{where(cell.src)}")
    return (raw >> i) & 1


def _slice(cell: Cell, port: str, n: int, width: int, k: int) -> list[Bit]:
    bits = cell.conn(port)
    if len(bits) != n * width:
        raise NetlistError(f"memory {cell.name}: {port} is {len(bits)} bits, expected {n * width}")
    return bits[k * width:(k + 1) * width]


def effective_addr(bits: list[Bit]) -> list[Bit]:
    """Drop high address bits tied to constant 0; they cannot change the address."""
    out = list(bits)
    while len(out) > 1 and out[-1] == "0":
        out.pop()
    return out


def check_in_range(cell: Cell, what: str, bits: list[Bit], size: int) -> None:
    """Refuse unless every value this address can take is below SIZE."""
    eff = effective_addr(bits)
    if any(b not in ("0", "1") for b in eff if isinstance(b, str)):
        raise UnsupportedError(f"memory {cell.name}: {what} address has undefined bits{where(cell.src)}")
    if all(isinstance(b, str) for b in eff):
        value = int("".join(reversed(eff)), 2)
        if value >= size:
            raise UnsupportedError(
                f"memory {cell.name}: {what} constant address {value} is out of range (SIZE {size}){where(cell.src)}")
        return
    if 2 ** len(eff) > size:
        raise UnsupportedError(
            f"memory {cell.name}: {what} address ({len(eff)} live bits) can exceed SIZE {size}; "
            f"Yosys leaves out-of-range accesses undefined{where(cell.src)}")


def parse(cell: Cell) -> MemSpec:
    """Validate a $mem_v2 cell against the supported subset and describe its ports."""
    if cell.type != "$mem_v2":
        raise UnsupportedError(f"cell {cell.name}: {cell.type} (only $mem_v2 memories are modelled){where(cell.src)}")
    size, width, abits = cell.p("SIZE"), cell.p("WIDTH"), cell.p("ABITS")
    offset, nrd, nwr = cell.p("OFFSET"), cell.p("RD_PORTS"), cell.p("WR_PORTS")
    memid = str(cell.params.get("MEMID", cell.name))
    if offset != 0:
        raise UnsupportedError(f"memory {cell.name}: OFFSET {offset} is not supported{where(cell.src)}")
    if nwr and cell.params.get("WR_PRIORITY_MASK", 0) not in (0, "0"):
        raise UnsupportedError(
            f"memory {cell.name}: nonzero WR_PRIORITY_MASK (bit layout undocumented, ignored by simlib){where(cell.src)}")

    wr: list[WrPort] = []
    for j in range(nwr):
        if not _bit(cell, "WR_CLK_ENABLE", j):
            raise UnsupportedError(f"memory {cell.name}: unclocked write port {j}{where(cell.src)}")
        clk = _slice(cell, "WR_CLK", nwr, 1, j)[0]
        if isinstance(clk, str):
            raise UnsupportedError(f"memory {cell.name}: write port {j} clock is a constant{where(cell.src)}")
        port = WrPort(j, _slice(cell, "WR_ADDR", nwr, abits, j), _slice(cell, "WR_DATA", nwr, width, j),
                      _slice(cell, "WR_EN", nwr, width, j), clk, bool(_bit(cell, "WR_CLK_POLARITY", j)))
        check_in_range(cell, f"write port {j}", port.addr, size)
        wr.append(port)

    rd: list[RdPort] = []
    for i in range(nrd):
        for rst in ("RD_ARST", "RD_SRST"):
            if _slice(cell, rst, nrd, 1, i) != ["0"]:
                raise UnsupportedError(f"memory {cell.name}: read port {i} uses {rst} (not modelled){where(cell.src)}")
        clocked = bool(_bit(cell, "RD_CLK_ENABLE", i))
        clk = None
        if clocked:
            clk = _slice(cell, "RD_CLK", nrd, 1, i)[0]
            if isinstance(clk, str):
                raise UnsupportedError(f"memory {cell.name}: read port {i} clock is a constant{where(cell.src)}")
        port = RdPort(i, clocked, _slice(cell, "RD_ADDR", nrd, abits, i), _slice(cell, "RD_DATA", nrd, width, i),
                      _slice(cell, "RD_EN", nrd, 1, i), clk,
                      bool(_bit(cell, "RD_CLK_POLARITY", i)) if clocked else True)
        if clocked:
            port.transparent = [bool(_bit(cell, "RD_TRANSPARENCY_MASK", i * nwr + j)) for j in range(nwr)]
            port.collision_x = [bool(_bit(cell, "RD_COLLISION_X_MASK", i * nwr + j)) for j in range(nwr)]
            if any(t and c for t, c in zip(port.transparent, port.collision_x)):
                raise UnsupportedError(
                    f"memory {cell.name}: read port {i} is both transparent and collision-x{where(cell.src)}")
        check_in_range(cell, f"read port {i}", port.addr, size)
        rd.append(port)
    return MemSpec(cell, memid, size, width, rd, wr)


def both_constant_and_different(a: list[Bit], b: list[Bit]) -> bool:
    """Two addresses that are different constants can never collide."""
    ea, eb = effective_addr(a), effective_addr(b)
    if not all(isinstance(x, str) for x in ea + eb):
        return False
    return int("".join(reversed(ea)), 2) != int("".join(reversed(eb)), 2)
