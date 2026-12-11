"""$mem_v2 -> one `Hw.Mem n w` State field, following simlib's $mem_v2.

Where simlib and the Yosys docs disagree or leave a result undefined, the
value becomes a free input (`x_...`) or the memory is refused.

- Async read port: the word at RD_ADDR now. RD_EN is ignored.
- Clocked read port: a State field that loads the old word on its edge when
  RD_EN=1. Transparency mask bit i*WR_PORTS+j: a same-edge write by port j
  shows through. Collision-x mask bit: those bits become free inputs.
- Write port: on its edge, WR_DATA[b] goes to bit b of WR_ADDR where WR_EN[b].
  Ports apply in index order. Two ports hitting the same bit on one edge get
  a free input, since simlib and the docs disagree on the winner.
- Wide ports are independent word accesses. INIT is ignored.

Refused: OFFSET != 0, addresses that can go out of range, read-port
ARST/SRST not tied low, unclocked ports or constant clocks, nonzero
WR_PRIORITY_MASK, and a read port both transparent and collision-x for the
same write port.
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
    pol: bool = True  # True = rising edge
    transparent: list[bool] = field(default_factory=list)  # per write port
    collision_x: list[bool] = field(default_factory=list)  # per write port


@dataclass
class WrPort:
    idx: int
    addr: list[Bit]
    data: list[Bit]
    en: list[Bit]
    clk: Bit
    pol: bool = True  # True = rising edge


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
    """Bit i of an integer parameter; refuses x."""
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
    """Drop high address bits tied to 0."""
    out = list(bits)
    while len(out) > 1 and out[-1] == "0":
        out.pop()
    return out


def check_in_range(cell: Cell, what: str, bits: list[Bit], size: int) -> None:
    """Refuse unless every reachable address is below SIZE."""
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
    """Check a $mem_v2 cell is in the supported subset and describe its ports."""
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
    """True if both are constants and differ."""
    ea, eb = effective_addr(a), effective_addr(b)
    if not all(isinstance(x, str) for x in ea + eb):
        return False
    return int("".join(reversed(ea)), 2) != int("".join(reversed(eb)), 2)
