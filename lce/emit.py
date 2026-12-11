"""Turn a flattened Yosys module into a Lean DUT model (the event model).

Shape of the generated model (see EVENT_MODEL.md):

* `Input`  - input ports that are not event inputs, plus free values: `x_...` for
             results Yosys leaves undefined, `m_...` for clock-domain crossings;
* `State`  - the level of every event input, every register, memory and clocked
             read port, and the crossing shadows `old_...`;
* `Event`  - one constructor per event input, i.e. per input bit wired straight
             to a clock or asynchronous control port of a storage cell or memory
             port. An event toggles that input;
* `step (s : State) (e : Event) (i : Input) : State` - the state after one event;
* `rtlOut (s : State) (i : Input) : Output` - the outputs in a state.

Every flip-flop is a call to its Hw.Cells definition (`cells.storage_call`) with
the edge ports' levels before and after the toggle; Lean decides whether it
fires. Each combinational cell is one `let`. Python decides nothing about what a
cell does; it only decides which cells an event reaches, from the netlist.
"""

from __future__ import annotations

import re
from dataclasses import dataclass, field
from pathlib import Path

from . import cells, memory
from .errors import EngineError, NetlistError, UnsupportedError, where
from .netlist import Bit, Cell, Module

LEAN_KEYWORDS = {
    "abbrev", "at", "axiom", "by", "calc", "class", "def", "deriving", "do", "else",
    "end", "example", "export", "for", "from", "fun", "have", "if", "import",
    "in", "inductive", "instance", "let", "local", "macro", "match", "mut",
    "namespace", "notation", "open", "partial", "private", "protected", "return",
    "section", "set_option", "show", "structure", "syntax", "then", "theorem",
    "universe", "unless", "variable", "where", "with", "true", "false", "nomatch",
}
# Names used by the generated code itself.
RESERVED = LEAN_KEYWORDS | {"s", "i", "e", "State", "Input", "Output", "Event", "step", "rtlOut"}


def lean_ident(name: str) -> str:
    """A readable, valid Lean identifier for a Verilog or Yosys name."""
    name = name.lstrip("\\$")
    name = re.sub(r"[^A-Za-z0-9_]", "_", name).strip("_") or "n"
    if name[0].isdigit():
        name = "n_" + name
    if name in RESERVED:
        name += "_"
    return name


def namespace_for(top: str) -> str:
    parts = [p for p in re.split(r"[^A-Za-z0-9]+", top) if p]
    return "Dut." + "".join(p[:1].upper() + p[1:] for p in parts)


@dataclass(eq=False)
class Word:
    """A named group of bits with one driver: an input, a state field or a cell output."""

    kind: str  # "input" | "state" | "wire" | "output"
    ident: str
    width: int
    ltype: str = ""  # Lean type when not `BitVec width` (memories: `Hw.Mem n w`)

    @property
    def lean_type(self) -> str:
        return self.ltype or f"BitVec {self.width}"

    @property
    def ref(self) -> str:
        return {"input": f"i.{self.ident}", "state": f"s.{self.ident}"}.get(self.kind, self.ident)


@dataclass(eq=False)
class Element:
    """Something that updates state when an event fires: a flip-flop, a memory write
    port or a clocked memory read port."""

    kind: str  # "flop" | "wr" | "rd"
    tag: str  # readable name, used in mask names
    cell: Cell
    roots: list[list[Bit]]  # the non-edge inputs it reads
    events: set[str]  # events that can fire it
    spec: memory.MemSpec | None = None
    port: object = None
    crossing: dict[str, set[int]] = field(default_factory=dict)  # event -> ids of crossing source words


class _SigCtx:
    """What a cell rule sees: `sig(bits)` plus `sig.oracle(cell, width)`."""

    def __init__(self, em: "Emitter", override: dict[Bit, str] | None = None, subst: bool = True) -> None:
        self._em, self._override, self._subst = em, override or {}, subst

    def __call__(self, bits: list[Bit]) -> str:
        return self._em.sig(bits, self._override, self._subst)

    def oracle(self, cell: Cell, width: int) -> str:
        return self._em.oracle(cell, width)


def tie_off_open_outputs(mod: Module) -> int:
    """Give every unconnected output pin of a known cell its own fresh net.

    Gate netlists leave unused outputs out of the instance (a `conb_1` tie cell
    used only for its LO pin has no HI connection). An output that drives
    nothing has no effect on any signal, so a fresh net that nobody reads is
    exactly its meaning. An unconnected *input* is different (a floating pin has
    no defined value) and stays an error. Returns the number of pins tied off."""
    used = [b for p in mod.ports.values() for b in p.bits if isinstance(b, int)]
    used += [b for c in mod.cells.values() for bits in c.conns.values() for b in bits if isinstance(b, int)]
    nxt = max(used, default=0) + 1
    n = 0
    for c in mod.cells.values():
        i = cells.info(c.type)
        if i is None:
            continue
        missing = [p for p in cells.outputs(c.type) if p not in c.conns]
        if not missing:
            continue
        widths = cells.output_widths(c)
        for p in missing:
            c.conns[p] = list(range(nxt, nxt + widths[p]))
            nxt += widths[p]
            n += 1
    return n


class Emitter:
    def __init__(self, mod: Module, namespace: str | None = None, source: str = "") -> None:
        self.mod = mod
        tie_off_open_outputs(mod)
        self.namespace = namespace or namespace_for(mod.name)
        self.source = source
        self.errors: list[str] = []

        self.flops: list[Cell] = []
        self.comb: list[Cell] = []
        self.mems: list[memory.MemSpec] = []
        self.driver: dict[int, tuple[Word, int]] = {}
        self.cell_of_word: dict[int, Cell] = {}  # id(wire word) -> cell
        self.out_words: dict[str, dict[str, Word]] = {}  # comb cell -> output port -> wire
        self.tuple_name: dict[str, str] = {}
        self.dropped: dict[str, int] = {}
        self.reg_word: dict[str, Word] = {}  # flop cell name -> State field
        self.wire_word: dict[str, Word] = {}
        self.inputs: list[Word] = []
        self.port_of_input: dict[int, str] = {}  # id(input word) -> port name
        self.outputs: list[tuple[Word, list[Bit], str]] = []
        self.events: list[tuple[str, Word, str, int]] = []  # (event name, level word, port, bit index)
        self.trig: dict[Bit, Word] = {}  # input bit -> its level word
        self.clk_alias: dict[Bit, tuple[Bit, bool]] = {}  # clock-tree net bit -> (input bit, inverted)
        self.clock_cells: set[str] = set()  # buffers/inverters on clock or reset trees
        self.nx_defs: dict[str, dict[str, str]] = {}  # event -> field -> its next-value definition
        self.out_defs: dict[str, str] = {}  # output field -> its definition
        self._def_names: set[str] = set(RESERVED)  # top-level definition names
        self.changers: dict[int, set[str]] = {}  # id(state word) -> events that can change it
        # id(state word) -> the clock events among them (not asynchronous controls)
        self.clock_changers: dict[int, set[str]] = {}
        self.elements: list[Element] = []
        self.shadows: dict[tuple[int, str], Word] = {}  # (id(source), reading event) -> State field
        self.state_words: list[Word] = []
        self._used: set[str] = set()
        self._input_fields: set[str] = set()
        self._state_fields: set[str] = set()
        self.oracles: dict[str, Word] = {}  # key -> free Input field (x results)
        self.masks: dict[str, Word] = {}  # key -> free Input field (crossing masks)
        self.mask_meta: dict[str, dict] = {}  # key -> {event, reader bit, source}
        self.mem_word: dict[str, Word] = {}
        self.rdreg_word: dict[tuple[str, int], Word] = {}
        self.memrd_cells: dict[str, tuple[memory.MemSpec, memory.RdPort]] = {}
        self.stateout: dict[str, tuple[str, Word]] = {}  # derived flop output -> (Lean fn, state word)
        self._subst: dict[int, str] = {}  # id(word) -> Lean name replacing its reference
        self._reads: dict[str, frozenset[int]] = {}
        self._xkey, self._xbase, self._xcount = "?", "const", 0

    # ------------------------------------------------------------ naming

    def _unique(self, base: str, used: set[str]) -> str:
        name, k = base, 1
        while name in used:
            k += 1
            name = f"{base}_{k}"
        used.add(name)
        return name

    def _best_name(self, bits: list[Bit]) -> str | None:
        """A visible Verilog net name that covers exactly these bits, if any; for a
        single bit, otherwise `net[k]` of a visible net that contains it."""
        for n in self.mod.netnames.values():
            if not n.hidden and n.bits == bits:
                return n.name
        if len(bits) == 1:
            for n in self.mod.netnames.values():
                if not n.hidden and bits[0] in n.bits:
                    return f"{n.name}[{n.bits.index(bits[0])}]"
        return None

    def _state(self, base: str, width: int, ltype: str = "") -> Word:
        w = Word("state", self._unique(lean_ident(base), self._state_fields), width, ltype)
        self.state_words.append(w)
        return w

    # ------------------------------------------------------------ analysis

    def _fail(self, msg: str) -> None:
        self.errors.append(msg)

    def _bind(self, bits: list[Bit], word: Word, what: str) -> None:
        for idx, b in enumerate(bits):
            if isinstance(b, str):
                self._fail(f"{what} drives a constant bit {b!r}; not supported")
                continue
            if b in self.driver:
                other = self.driver[b][0]
                self._fail(f"net bit {b} has two drivers: {other.ident} and {word.ident}")
                continue
            self.driver[b] = (word, idx)

    def analyse(self) -> None:
        mod = self.mod
        for cell in mod.cells.values():
            try:
                kind = cells.classify(cell)
                if kind == "flop":
                    self.flops.append(cell)
                elif kind == "memory":
                    self.mems.append(memory.parse(cell))
                elif kind == "drop":
                    self.dropped[cell.type] = self.dropped.get(cell.type, 0) + 1
                else:
                    self.comb.append(cell)
            except EngineError as e:
                self._fail(str(e))

        # Event inputs: every bit on an edge port must be a top-level input bit
        # (or a constant, which never toggles).
        in_bit: dict[Bit, tuple[str, int]] = {}
        for port in mod.ports.values():
            if port.direction == "input":
                for k, b in enumerate(port.bits):
                    if isinstance(b, int):
                        in_bit[b] = (port.name, k)
        trig_bits: list[Bit] = []

        # Clock trees: an edge port may be reached from its input pin through a chain
        # of cells that are exactly buffers or inverters (decided from each cell's
        # documented function, cells.buffer_kind). Such a pin sees that input's level,
        # negated once per inverter. Any other cell on the path is refused below.
        comb_drv: dict[Bit, Cell] = {}
        for c in self.comb:
            for p in cells.outputs(c.type):
                for bb in c.conn(p):
                    if isinstance(bb, int):
                        comb_drv[bb] = c

        def through_buffers(b: Bit) -> tuple[Bit, bool, list[Cell]] | None:
            inv, seen, chain = False, set(), []
            while b not in in_bit:
                if not isinstance(b, int) or b in seen or b not in comb_drv:
                    return None
                seen.add(b)
                c = comb_drv[b]
                kind = cells.buffer_kind(c)
                if kind is None:
                    return None
                chain.append(c)
                inv ^= kind == "inv"
                b = c.conn(cells.inputs(c.type)[0])[0]
            return b, inv, chain

        def need(b: Bit, what: str, src: str) -> None:
            if isinstance(b, str):
                if b not in ("0", "1"):
                    self._fail(f"{what} is tied to {b!r}{where(src)}")
                return
            if b not in in_bit:
                tb = through_buffers(b)
                if tb is None:
                    self._fail(f"{what} is driven by logic or a register, not by an input port or a "
                               f"buffer/inverter chain from one (gated or derived clocks and resets "
                               f"are not modelled){where(src)}")
                    return
                self.clk_alias[b] = (tb[0], tb[1])
                for c in tb[2]:
                    self.clock_cells.add(c.name)
                b = tb[0]
            if b not in trig_bits:
                trig_bits.append(b)

        for f in self.flops:
            for p in cells.info(f.type)["edge_ports"]:
                for b in f.conn(p):
                    need(b, f"cell {f.name} ({f.type}) port {p}", f.src)
        for spec in self.mems:
            for p in spec.wr:
                need(p.clk, f"memory {spec.cell.name} write port {p.idx} clock", spec.cell.src)
            for p in spec.rd:
                if p.clocked:
                    need(p.clk, f"memory {spec.cell.name} read port {p.idx} clock", spec.cell.src)
            # Memory ports compare their clock with the input level directly: allow
            # buffers on a memory clock, but not an inverting chain.
            for p in list(spec.wr) + [q for q in spec.rd if q.clocked]:
                if p.clk in self.clk_alias:
                    if self.clk_alias[p.clk][1]:
                        self._fail(f"memory {spec.cell.name} port {p.idx}: clock through an inverting "
                                   f"chain is not modelled{where(spec.cell.src)}")
                    else:
                        p.clk = self.clk_alias[p.clk][0]
        trig_set = set(trig_bits)

        # Inputs. A port carrying event bits becomes State levels, one per bit.
        for port in mod.ports.values():
            if port.direction != "input":
                continue
            tb = [b for b in port.bits if b in trig_set]
            if tb:
                if len(tb) != len(port.bits):
                    self._fail(f"input {port.name} mixes event bits (clock or async control) and data bits")
                    continue
                for k, b in enumerate(port.bits):
                    name = port.name if len(port.bits) == 1 else f"{port.name}_{k}"
                    w = self._state(name, 1)
                    self.trig[b] = w
                    self.events.append((w.ident, w, port.name, k))
                    self.changers[id(w)] = {w.ident}
                    self._bind([b], w, f"input {port.name}")
                continue
            w = Word("input", self._unique(lean_ident(port.name), self._input_fields), len(port.bits))
            self.inputs.append(w)
            self.port_of_input[id(w)] = port.name
            self._bind(port.bits, w, f"input {port.name}")

        def ev_of(bits: list[Bit]) -> set[str]:
            bits = [self.clk_alias[b][0] if b in self.clk_alias else b for b in bits]
            return {self.trig[b].ident for b in bits if b in self.trig}

        # Flip-flops become State fields. A simlib flop's state is its output Q; a
        # Liberty flop keeps an internal state (IQ), and each output pin is a
        # function of it (`state_outputs`), emitted as a derived wire.
        for k, f in enumerate(self.flops, 1):
            fi = cells.info(f.type)
            st = fi["state_ports"][0]
            if st in cells.outputs(f.type):
                q = f.conn(st)
                w = self._state(self._best_name(q) or f"reg_{k}", len(q))
                self._bind(q, w, f"register {f.name}")
            else:
                outs = [o for o in cells.outputs(f.type) if f.conn(o)]
                plain = [o for o in outs if fi.get("state_output_src", {}).get(o, "").strip("() ") == st]
                base = next((self._best_name(f.conn(o)) for o in plain + outs if self._best_name(f.conn(o))), None)
                w = self._state(base or f"reg_{k}", 1)
                for o in outs:
                    syn = Cell(name=f"{f.name}#{o}", type="$stateout", params={}, conns={"Y": f.conn(o)},
                               directions={"Y": "output"}, src=f.src)
                    self.stateout[syn.name] = (fi["state_outputs"][o], w)
                    self.comb.append(syn)
            self.reg_word[f.name] = w
            edge = fi["edge_ports"]
            evs = ev_of([b for p in edge for b in f.conn(p)])
            self.changers[id(w)] = evs
            # the clock is the first edge port (Yosys cells: CLK; Liberty: gen_liberty.py puts
            # the clocked_on pin first, then clear and preset)
            self.clock_changers[id(w)] = ev_of(list(f.conn(edge[0])))
            roots = [f.conn(p) for p in cells.inputs(f.type) if p not in edge]
            self.elements.append(Element("flop", w.ident, f, roots, evs))

        # Memories: one Hw.Mem field; clocked read ports hold their data in State;
        # combinational read ports are wires (synthetic cells).
        for spec in self.mems:
            mw = self._state(spec.memid, spec.width, f"Hw.Mem {spec.size} {spec.width}")
            self.mem_word[spec.cell.name] = mw
            self.changers[id(mw)] = ev_of([p.clk for p in spec.wr])
            self.clock_changers[id(mw)] = self.changers[id(mw)]
            for p in spec.wr:
                self.elements.append(Element("wr", f"{mw.ident}_w{p.idx}", spec.cell, [p.addr, p.data, p.en],
                                             ev_of([p.clk]), spec, p))
            for port in spec.rd:
                if port.clocked:
                    w = self._state(self._best_name(port.data) or f"{mw.ident}_rd{port.idx}", spec.width)
                    self.rdreg_word[(spec.cell.name, port.idx)] = w
                    self._bind(port.data, w, f"memory {spec.cell.name} read port {port.idx}")
                    self.changers[id(w)] = ev_of([port.clk])
                    self.clock_changers[id(w)] = self.changers[id(w)]
                    # a transparent or collision-x read also reads those write ports' signals
                    extra = [b for j, wp in enumerate(spec.wr) if port.transparent[j] or port.collision_x[j]
                             for b in (wp.addr, wp.data, wp.en)]
                    self.elements.append(Element("rd", w.ident, spec.cell, [port.addr, port.en] + extra,
                                                 ev_of([port.clk]), spec, port))
                    for j, wp in enumerate(spec.wr):
                        if (port.transparent[j] or port.collision_x[j]) and \
                                (wp.clk != port.clk or wp.pol != port.pol):
                            self._fail(f"memory {spec.cell.name}: read port {port.idx} is transparent or "
                                       f"collision-x with write port {j} on another clock edge "
                                       f"(undefined in Yosys){where(spec.cell.src)}")
                else:
                    syn = Cell(name=f"{spec.cell.name}#rd{port.idx}", type="$memrd_async", params={},
                               conns={"ADDR": port.addr, "Y": port.data},
                               directions={"ADDR": "input", "Y": "output"}, src=spec.cell.src)
                    self.memrd_cells[syn.name] = (spec, port)
                    self.comb.append(syn)

        # Combinational cells become let-bound wires, one per output port.
        self._used = set(RESERVED)
        counters: dict[str, int] = {}
        for c in self.comb:
            outs = ["Y"] if (c.name in self.memrd_cells or c.name in self.stateout) else cells.outputs(c.type)
            kind = c.type.lstrip("$")
            counters[kind] = counters.get(kind, 0) + 1
            fallback = f"{kind}_{counters[kind]}"
            if c.name in self.memrd_cells:
                spec, port = self.memrd_cells[c.name]
                fallback = f"{self.mem_word[spec.cell.name].ident}_rd{port.idx}"
            if c.name in self.stateout:
                fallback = f"{self.stateout[c.name][1].ident}_{c.name.rsplit('#', 1)[1]}"
            self.out_words[c.name] = {}
            for p in outs:
                bits = c.conn(p)
                name = self._best_name(bits) or (fallback if len(outs) == 1 else f"{fallback}_{p}")
                w = Word("wire", self._unique(lean_ident(name), self._used), len(bits))
                self.out_words[c.name][p] = w
                self.cell_of_word[id(w)] = c
                self._bind(bits, w, f"cell {c.name} output {p}")
            self.wire_word[c.name] = self.out_words[c.name][outs[0]]
            if len(outs) > 1:
                self.tuple_name[c.name] = self._unique(lean_ident(fallback), self._used)

        out_fields: set[str] = set()
        for port in mod.ports.values():
            if port.direction == "output":
                w = Word("output", self._unique(lean_ident(port.name), out_fields), len(port.bits))
                self.outputs.append((w, port.bits, port.name))

        if self.errors:
            raise EngineError(self._report())

        # Per event: races (a firing element reading the input that toggles) and
        # clock-domain crossings (reads of state another event can change).
        try:
            for el in self.elements:
                for ev in sorted(el.events):
                    reads = self._reads_of(el.roots)
                    if el.kind == "rd":
                        reads |= {id(self.mem_word[el.spec.cell.name])}
                    lvl = next(w for (n, w, _, _) in self.events if n == ev)
                    if id(lvl) in reads:
                        self._fail(f"{self._what(el)} reads input {lvl.ident} in its data, enable or address "
                                   f"logic and is clocked by it: Verilog leaves this race open{where(el.cell.src)}")
                    el.crossing[ev] = {w for w in reads if self.changers.get(w, set()) - {ev}}
                    # deterministic field order: shadows follow the order of their sources
                    order = {id(sw): k for k, sw in enumerate(self.state_words)}
                    for w in sorted(el.crossing[ev], key=lambda wid: order.get(wid, 1 << 30)):
                        if (w, ev) not in self.shadows:
                            src = self._word_by_id(w)
                            self.shadows[(w, ev)] = self._state(f"old_{src.ident}_{ev}", src.width, src.ltype)
        except EngineError as e:
            self._fail(str(e))
        if self.errors:
            raise EngineError(self._report())

    def _what(self, el: Element) -> str:
        if el.kind == "flop":
            return f"register {el.cell.name} ({el.cell.type})"
        if el.port is None:
            return f"memory {el.cell.name} write ports"
        return f"memory {el.cell.name} {'write' if el.kind == 'wr' else 'read'} port {el.port.idx}"

    def _word_by_id(self, wid: int) -> Word:
        return next(w for w in self.state_words if id(w) == wid)

    def _report(self) -> str:
        lines = [f"Lean Chip Engine stopped: {len(self.errors)} problem(s) in module {self.mod.name}"]
        lines += [f"  - {e}" for e in self.errors]
        return "\n".join(lines)

    # ------------------------------------------------------------ dependencies

    def _cell_inputs(self, c: Cell) -> list[str]:
        if c.name in self.stateout:
            return []
        return ["ADDR"] if c.name in self.memrd_cells else cells.inputs(c.type)

    def _deps(self, cell: Cell) -> list[Cell]:
        out = []
        for pname in self._cell_inputs(cell):
            for b in cell.conn(pname):
                if isinstance(b, int) and b in self.driver:
                    word = self.driver[b][0]
                    if word.kind == "wire":
                        out.append(self.cell_of_word[id(word)])
        return out

    def _cell_reads(self, c: Cell) -> frozenset[int]:
        """Ids of the State words a combinational cell depends on, transitively."""
        if c.name in self._reads:
            return self._reads[c.name]
        self._reads[c.name] = frozenset()  # loops are reported by _cone
        acc: set[int] = set()
        if c.name in self.memrd_cells:
            acc.add(id(self.mem_word[self.memrd_cells[c.name][0].cell.name]))
        if c.name in self.stateout:
            acc.add(id(self.stateout[c.name][1]))
        for pname in self._cell_inputs(c):
            for b in c.conn(pname):
                if isinstance(b, int) and b in self.driver:
                    word = self.driver[b][0]
                    if word.kind == "state":
                        acc.add(id(word))
                    elif word.kind == "wire":
                        acc |= self._cell_reads(self.cell_of_word[id(word)])
        self._reads[c.name] = frozenset(acc)
        return self._reads[c.name]

    def _reads_of(self, roots: list[list[Bit]]) -> set[int]:
        self._cone(roots)  # raises on combinational loops
        acc: set[int] = set()
        for bits in roots:
            for b in bits:
                if isinstance(b, int) and b in self.driver:
                    word = self.driver[b][0]
                    if word.kind == "state":
                        acc.add(id(word))
                    elif word.kind == "wire":
                        acc |= self._cell_reads(self.cell_of_word[id(word)])
        return acc

    def _cone(self, roots: list[list[Bit]]) -> list[Cell]:
        """Combinational cells needed for the given bit lists, in dependency order."""
        order: list[Cell] = []
        state: dict[str, int] = {}

        def visit(c: Cell) -> None:
            mark = state.get(c.name)
            if mark == 2:
                return
            if mark == 1:
                raise NetlistError(f"combinational loop through cell {c.name}{where(c.src)}")
            state[c.name] = 1
            for d in self._deps(c):
                visit(d)
            state[c.name] = 2
            order.append(c)

        for bits in roots:
            for b in bits:
                if isinstance(b, int) and b in self.driver and self.driver[b][0].kind == "wire":
                    visit(self.cell_of_word[id(self.driver[b][0])])
        return order

    # ------------------------------------------------------------ expressions

    def _xctx(self, key: str, base: str) -> None:
        """Name the place whose `x` constants the next sig() calls translate (one free
        Input field per run of `x` bits, keyed by place and position)."""
        self._xkey, self._xbase, self._xcount = key, base, 0

    def sig(self, bits: list[Bit], override: dict[Bit, str] | None = None, subst: bool = True) -> str:
        """Lean expression for a list of bits (LSB first).

        Constant 0/1 bits become literals; each run of `x` bits becomes a free input;
        `z` is refused. `override` replaces single bits (an event input's level after
        the toggle); `subst` applies the crossing captures of the element being emitted.
        """
        if not bits:
            raise NetlistError("zero-width signal")
        override = override or {}
        runs: list[tuple[object, int, list[Bit]]] = []
        for b in bits:
            if b in override:
                runs.append(("ovr", 0, [b]))
                continue
            if isinstance(b, str):
                kind = "x" if b == "x" else None
                if b not in ("0", "1", "x"):
                    raise UnsupportedError(f"constant bit {b!r} (tri-state) at {self._xkey}")
                if runs and runs[-1][0] == kind and isinstance(runs[-1][0], (str, type(None))) and runs[-1][0] != "ovr":
                    runs[-1][2].append(b)
                else:
                    runs.append((kind, 0, [b]))
                continue
            if b not in self.driver:
                raise NetlistError(f"net bit {b} has no driver (used at {self._xkey})")
            word, idx = self.driver[b]
            last = runs[-1] if runs else None
            if last and last[0] is word and last[1] + len(last[2]) == idx:
                last[2].append(b)
            else:
                runs.append((word, idx, [b]))

        pieces = []
        for word, start, rbits in runs:
            n = len(rbits)
            if word == "ovr":
                pieces.append(override[rbits[0]])
            elif word == "x":
                key = f"{self._xkey}#x{self._xcount}"
                suffix = f"_{self._xcount}" if self._xcount else ""
                self._xcount += 1
                pieces.append(self.oracle_named(key, f"x_{self._xbase}{suffix}", n))
            elif word is None:
                pieces.append(f"0b{''.join(reversed(rbits))}#{n}")
            else:
                ref = self._subst.get(id(word), word.ref) if subst else word.ref
                if start == 0 and n == word.width:
                    pieces.append(ref)
                else:
                    pieces.append(f"{ref}.extractLsb' {start} {n}")
        if len(pieces) == 1:
            return pieces[0]
        return " ++ ".join(f"({p})" for p in reversed(pieces))

    def oracle(self, cell: Cell, width: int) -> str:
        """A fresh, unconstrained Input field standing for the `x` result of `cell`
        (one per cell, shared by every use)."""
        return self.oracle_named(cell.name, "x_" + self.wire_word[cell.name].ident, width)

    def oracle_named(self, key: str, base: str, width: int) -> str:
        if key not in self.oracles:
            w = Word("input", self._unique(base, self._input_fields), width)
            self.oracles[key] = w
            self.inputs.append(w)
        return self.oracles[key].ref

    def mask(self, key: str, base: str, width: int, ltype: str = "", meta: dict | None = None) -> str:
        """Free Input field choosing, per source bit, old or new value, for one capturing
        state bit (`meta`: event, reading bit, source)."""
        if key not in self.masks:
            w = Word("input", self._unique(lean_ident(base), self._input_fields), width, ltype)
            self.masks[key] = w
            self.mask_meta[key] = meta or {}
            self.inputs.append(w)
        return self.masks[key].ref

    # ------------------------------------------------------------ cells

    def _addr(self, bits: list[Bit]) -> tuple[str, str]:
        eff = memory.effective_addr(bits)
        expr = self.sig(eff)
        if all(isinstance(b, str) for b in eff):
            return expr, "(by decide)"
        return expr, "(Hw.inRange _ (by decide))"

    def _emit_cell(self, c: Cell, names: dict[str, str], tname: str | None,
                   cap: tuple[str, str] | None = None) -> list[str]:
        """Lines for one combinational cell, its outputs bound to `names`.
        `cap` = (shadow memory field, mask) turns a memory read into a crossing read."""
        lines = []
        w0 = self.wire_word[c.name]
        self._xctx(c.name, w0.ident)
        if c.name in self.stateout:
            fn, sw = self.stateout[c.name]
            ref = self._subst.get(id(sw), sw.ref)
            note = f"-- {fn.rsplit('.', 1)[1]}: output {c.name.rsplit('#', 1)[1]} of a flip-flop, from its state"
            return [f"  {note}", f"  let {names['Y']} : BitVec {w0.width} := {fn} ({ref})"]
        if c.name in self.memrd_cells:
            spec, port = self.memrd_cells[c.name]
            a, pf = self._addr(port.addr)
            mw = self.mem_word[spec.cell.name]
            mref = self._subst.get(id(mw), mw.ref)
            expr = f"Hw.Mem.read {mref} ({a}) {pf}"
            note = f"-- $mem_v2 {spec.memid} combinational read port {port.idx}"
            if mref != mw.ref:
                note += f" [crossing: reads the captured memory {mref}]"
            if c.src:
                note += f"  {c.src}"
            return [f"  {note}", f"  let {names['Y']} : BitVec {w0.width} := {expr}"]
        expr = cells.call(c, _SigCtx(self))
        note = f"-- {c.type}"
        if c.src:
            note += f"  {c.src}"
        if c.name in self.oracles:
            note += f"  [x cases: free input {self.oracles[c.name].ref}]"
        lines.append(f"  {note}")
        outs = self.out_words[c.name]
        if len(outs) == 1:
            (port,) = outs
            lines.append(f"  let {names[port]} : BitVec {outs[port].width} := {expr}")
        else:
            lines.append(f"  let {tname} := {expr}")
            for k, (port, ow) in enumerate(outs.items()):
                lines.append(f"  let {names[port]} : BitVec {ow.width} := {tname}{cells.projection(k, len(outs))}")
        return lines

    def _shared_lets(self, roots: list[list[Bit]], tainted: set[int]) -> list[str]:
        lines = []
        for c in self._cone(roots):
            if self._cell_reads(c) & tainted:
                continue
            names = {p: w.ident for p, w in self.out_words[c.name].items()}
            lines += self._emit_cell(c, names, self.tuple_name.get(c.name))
        return lines

    # ------------------------------------------------------------ events

    def _event_fn(self, ev: str, lvl: Word) -> list[str]:
        """`def on_<ev>`: the state after input `ev` toggles."""
        new_lvl = f"(~~~s.{lvl.ident})"
        over = {b: new_lvl for b, w in self.trig.items() if w is lvl}
        # Clock-tree nets: the level of their input before and after this toggle,
        # negated when the chain inverts (only the toggled input changes).
        old_over: dict[Bit, str] = {}
        new_over: dict[Bit, str] = dict(over)
        for b, (ib, inv) in self.clk_alias.items():
            w = self.trig[ib]
            o = f"s.{w.ident}"
            n = new_lvl if w is lvl else o
            old_over[b] = f"(~~~{o})" if inv else o
            new_over[b] = f"(~~~{n})" if inv else n
        edge_old, edge_new = _SigCtx(self, old_over, subst=False), _SigCtx(self, new_over, subst=False)
        els = [el for el in self.elements if ev in el.events]
        tainted = set().union(*[el.crossing[ev] for el in els]) if els else set()
        lines = self._shared_lets([r for el in els for r in el.roots], tainted)
        nexts: dict[int, str] = {}  # id(state word) -> name of its value after the event
        mem_cur: dict[str, str] = {}  # memory cell -> current contents name
        fire: dict[bool, str] = {}

        def fire_name(pol: bool) -> str:
            if pol not in fire:
                fire[pol] = self._unique(f"fires_{lvl.ident}_{'rise' if pol else 'fall'}", self._used)
                lines.append(f"  -- does this toggle of {lvl.ident} make a {'rising' if pol else 'falling'} edge?")
                lines.append(f"  let {fire[pol]} : Bool := Hw.Cells.rose {'true' if pol else 'false'} "
                             f"(s.{lvl.ident}) {new_lvl}")
            return fire[pol]

        def bits_of(field: str, width: int, word: int | None = None) -> list[tuple[str, dict]]:
            """(tag, meta) for each physical bit of a state field (or of one memory word)."""
            out = []
            for j in range(width):
                if word is not None:
                    tag = f"{field}_{word}__{j}"
                else:
                    tag = field if width == 1 else f"{field}_{j}"
                out.append((tag, {"field": field, "word": word, "bit": j}))
            return out

        def per_bit(el: Element, bits: list[tuple[str, dict]], compute, width: int, ltype: str,
                    name: str, note: str) -> None:
            """Evaluate `compute()` once per capturing bit, each with its own crossing
            captures, keep that bit, and assemble the next value (per-bit crossing rule)."""
            parts = []
            for tag, meta in bits:
                lines.extend(self._crossing_prelude(el, ev, tag, meta))
                expr = compute()
                pn = self._unique(f"{name}_{tag}", self._used)
                if meta["word"] is None:
                    lines.append(f"  let {pn} : BitVec 1 := ({expr}).extractLsb' {meta['bit']} 1")
                else:
                    lines.append(f"  let {pn} : BitVec 1 := (Hw.Mem.at ({expr}) {meta['word']}).extractLsb' {meta['bit']} 1")
                parts.append(pn)
                self._subst = {}
            lines.append(f"  -- {note}: bits assembled")
            if ltype:
                n = len(bits) // width
                words = []
                for k in range(n):
                    ws = parts[k * width:(k + 1) * width]
                    words.append(" ++ ".join(f"({p})" for p in reversed(ws)))
                lines.append(f"  let {name} : {ltype} := #v[{', '.join(words)}]")
            else:
                lines.append(f"  let {name} : BitVec {width} := " + " ++ ".join(f"({p})" for p in reversed(parts)))

        wp_sig: dict[tuple[str, int], tuple[str, str, str, str]] = {}
        for el in els:
            if el.kind != "flop":
                continue
            src = f"  {el.cell.src}" if el.cell.src else ""
            w = self.reg_word[el.cell.name]
            st = {cells.info(el.cell.type)["state_ports"][0]: f"s.{w.ident}"}

            def flop_expr(el=el, w=w, st=st):
                self._xctx(f"{el.cell.name}#{ev}", f"{w.ident}_d")
                return cells.storage_call(el.cell, _SigCtx(self), edge_old, edge_new, st)

            name = self._unique(f"{w.ident}_next", self._used)
            if el.crossing.get(ev):
                per_bit(el, bits_of(w.ident, w.width), flop_expr, w.width, "", name, f"{el.cell.type}{src}")
            else:
                expr = flop_expr()
                lines.append(f"  -- {el.cell.type}{src}")
                lines.append(f"  let {name} : BitVec {w.width} := {expr}")
            nexts[id(w)] = name

        # Memories: write ports of this event, in index order, then same-edge collisions.
        for spec in self.mems:
            wels = [el for el in els if el.kind == "wr" and el.spec is spec]
            if not wels:
                continue
            mw = self.mem_word[spec.cell.name]

            def chain(spec=spec, wels=wels, mw=mw) -> str:
                cur = f"s.{mw.ident}"
                local: dict[int, tuple[str, str, str, str]] = {}
                nshare = [0]

                def share(cur: str) -> tuple[str, str]:
                    # Each port reads `cur` twice (write branch, hold branch). Writing it out
                    # twice doubles the text per port (2^ports), so a compound `cur` is bound
                    # once with `let`. A plain name is used as is, so a one-port memory's
                    # text does not change.
                    if re.fullmatch(r"[A-Za-z_][A-Za-z_0-9.]*", cur):
                        return "", cur
                    v = f"{mw.ident}_m{nshare[0]}"
                    nshare[0] += 1
                    return f"let {v} : {mw.lean_type} := {cur}; ", v

                for el in wels:
                    p = el.port
                    self._xctx(f"{spec.cell.name}#w{p.idx}", f"{mw.ident}_w{p.idx}")
                    a, pf = self._addr(p.addr)
                    local[p.idx] = (a, pf, self.sig(p.data), self.sig(p.en))
                    a, pf, d, en = local[p.idx]
                    pre, c = share(cur)
                    cur = f"({pre}if {fire_name(p.pol)} then Hw.Mem.write {c} ({a}) {pf} ({d}) ({en}) else {c})"
                ports = [el.port for el in wels]
                for k, p in enumerate(ports):
                    for q in ports[k + 1:]:
                        if p.pol != q.pol or memory.both_constant_and_different(p.addr, q.addr):
                            continue
                        x = self.oracle_named(f"{spec.cell.name}#w{p.idx}w{q.idx}", f"x_{mw.ident}_w{p.idx}_w{q.idx}",
                                              spec.width)
                        pa, ppf, _, pen = local[p.idx]
                        qa, qpf, _, qen = local[q.idx]
                        pre, c = share(cur)
                        cur = (f"({pre}if {fire_name(p.pol)} then Hw.Mem.collide {c} ({pa}) {ppf} ({qa}) {qpf} "
                               f"({pen}) ({qen}) {x} else {c})")
                for k_, v_ in local.items():
                    wp_sig[(spec.cell.name, k_)] = v_  # the last (word-level) call wins
                return cur

            name = self._unique(f"{mw.ident}_next", self._used)
            src = f"  {spec.cell.src}" if spec.cell.src else ""
            crossing = set().union(*[el.crossing.get(ev, set()) for el in wels])
            if crossing:
                merged = Element("wr", mw.ident, spec.cell, [r for el in wels for r in el.roots], set(), spec,
                                 None, {ev: crossing})
                bits = [b for k in range(spec.size) for b in bits_of(mw.ident, spec.width, k)]
                per_bit(merged, bits, chain, spec.width, mw.lean_type, name,
                        f"$mem_v2 {spec.memid} write ports, per memory bit{src}")
                self._subst = {}
                self._xctx(f"{spec.cell.name}#wsig", mw.ident)
                chain()  # word-level port signals, for transparent reads
            else:
                expr = chain()
                lines.append(f"  -- $mem_v2 {spec.memid} write ports{src}")
                lines.append(f"  let {name} : {mw.lean_type} := {expr}")
            nexts[id(mw)] = name

        # Clocked read ports read the memory before this event's writes.
        for el in els:
            if el.kind != "rd":
                continue
            spec, port = el.spec, el.port
            mw = self.mem_word[spec.cell.name]
            field_w = self.rdreg_word[(spec.cell.name, port.idx)]
            if el.crossing.get(ev) and (any(port.transparent) or any(port.collision_x)):
                raise UnsupportedError(f"memory {spec.cell.name} read port {port.idx}: a crossing read port with "
                                       f"transparency or collision-x is not modelled yet{where(spec.cell.src)}")

            def rd_expr(spec=spec, port=port, mw=mw, field_w=field_w) -> str:
                self._xctx(f"{spec.cell.name}#rd{port.idx}", field_w.ident)
                a, pf = self._addr(port.addr)
                v = f"Hw.Mem.read {self._subst.get(id(mw), mw.ref)} ({a}) {pf}"
                for j, wp in enumerate(spec.wr):
                    if (spec.cell.name, j) not in wp_sig:
                        continue
                    wa, _, wd, wen = wp_sig[(spec.cell.name, j)]
                    if port.transparent[j]:
                        v = f"Hw.bypass ({v}) ({a}) ({wa}) ({wd}) ({wen})"
                    if port.collision_x[j]:
                        x = self.oracle_named(f"{spec.cell.name}#rd{port.idx}w{j}", f"x_{field_w.ident}_w{j}",
                                              spec.width)
                        v = f"Hw.bypass ({v}) ({a}) ({wa}) ({x}) ({wen})"
                cond = fire_name(port.pol)
                if port.en != ["1"]:
                    cond = f"{cond} && ({self.sig(port.en)}) == 1#1"
                return f"if {cond} then {v} else s.{field_w.ident}"

            name = self._unique(f"{field_w.ident}_next", self._used)
            notes = [f"transparent to write port {j}" for j, t in enumerate(port.transparent) if t]
            notes += [f"collision-x with write port {j}" for j, c in enumerate(port.collision_x) if c]
            extra = f" ({', '.join(notes)})" if notes else ""
            src = f"  {spec.cell.src}" if spec.cell.src else ""
            note = f"$mem_v2 {spec.memid} clocked read port {port.idx}{extra}{src}"
            if el.crossing.get(ev):
                per_bit(el, bits_of(field_w.ident, spec.width), rd_expr, spec.width, "", name, note)
            else:
                expr = rd_expr()
                lines.append(f"  -- {note}")
                lines.append(f"  let {name} : BitVec {spec.width} := {expr}")
            nexts[id(field_w)] = name
            self._subst = {}

        nexts[id(lvl)] = new_lvl
        rec: list[tuple[str, str]] = [(self._word_by_id(w).ident, v) for w, v in nexts.items()]
        # Crossing shadows: settled for this event; tracked when another reader's source
        # changes (`trackClk` at the source's clock edge, `track` at an asynchronous control).
        for (wid, reader), sh in self.shadows.items():
            src = self._word_by_id(wid)
            if reader == ev:
                rec.append((sh.ident, nexts.get(wid, f"s.{src.ident}")))
            elif wid in nexts:
                fn = "trackClk" if ev in self.clock_changers.get(wid, set()) else "track"
                track = f"Hw.Mem.{fn}" if src.ltype else f"Hw.{fn}"
                rec.append((sh.ident, f"{track} s.{sh.ident} s.{src.ident} ({nexts[wid]})"))
        types = {w.ident: w.lean_type for w in self.state_words}
        defs, calls = self._split_defs(f"nx_{lvl.ident}", lines, [(k, types[k], v) for k, v in rec],
                                       f"after input `{self._port_of_level(lvl)}` toggles")
        self.nx_defs[lvl.ident] = {k: d for k, d in calls.items() if d}
        body = defs + [f"/-- Input `{self._port_of_level(lvl)}` toggles: every field, each from its own definition. -/",
                       f"def on_{lvl.ident} (s : State) (i : Input) : State :="]
        body += ["  { s with"] + [f"    {k} := {f'{calls[k]} s i' if calls[k] else v}," for k, v in rec]
        body[-1] = body[-1][:-1] + " }"
        return body + [""]

    _LET = re.compile(r"^\s*let ([A-Za-z_][A-Za-z0-9_']*)\b")
    _TOK = re.compile(r"[A-Za-z_][A-Za-z0-9_']*")

    def _split_defs(self, base: str, lines: list[str], results: list[tuple[str, str, str]],
                    what: str) -> tuple[list[str], dict[str, str | None]]:
        """One definition per result field, holding only the `let`s its value depends on
        (its cone), in their original order with their comments. A value that needs no
        `let` stays inline (None). Proofs then unfold one field at a time."""
        lets: list[tuple[str, list[str], str]] = []
        pending: list[str] = []
        for ln in lines:
            m = self._LET.match(ln)
            if not m:
                pending.append(ln)
                continue
            lets.append((m.group(1), pending + [ln], ln.split(":=", 1)[1] if ":=" in ln else ln))
            pending = []
        idx = {n: k for k, (n, _, _) in enumerate(lets)}
        deps = [[idx[t] for t in set(self._TOK.findall(body)) if t in idx and idx[t] < k]
                for k, (_, _, body) in enumerate(lets)]
        defs: list[str] = []
        calls: dict[str, str | None] = {}
        for field, ltype, expr in results:
            todo = [idx[t] for t in set(self._TOK.findall(expr)) if t in idx]
            seen: set[int] = set()
            while todo:
                k = todo.pop()
                if k not in seen:
                    seen.add(k)
                    todo.extend(deps[k])
            if not seen:
                calls[field] = None
                continue
            name = self._unique(f"{base}__{field}", self._def_names)
            calls[field] = name
            defs += [f"/-- `{field}` {what}. -/", f"def {name} (s : State) (i : Input) : {ltype} :="]
            for k in sorted(seen):
                defs += lets[k][1]
            defs += [f"  {expr}", ""]
        return defs, calls

    def _port_of_level(self, lvl: Word) -> str:
        for n, w, port, k in self.events:
            if w is lvl:
                return port if sum(1 for e in self.events if e[2] == port) == 1 else f"{port}[{k}]"
        return lvl.ident

    def _crossing_prelude(self, el: Element, ev: str, tag: str, meta: dict) -> list[str]:
        """Captures for ONE capturing state bit (`tag`): each crossing source is seen old
        or new per source bit through this bit's own mask (memories: a mask over the
        whole memory), and the logic between the sources and `el` gets private copies."""
        self._subst = {}
        xs = el.crossing.get(ev, set())
        if not xs:
            return []
        lines = [f"  -- crossing into {tag} ({self._what(el)}): values another event can change are seen "
                 f"old or new per bit, chosen for this bit alone"]
        for wid in sorted(xs, key=lambda w: self._word_by_id(w).ident):
            src = self._word_by_id(wid)
            old = self.shadows[(wid, ev)].ident
            m = self.mask(f"{ev}#{tag}#{src.ident}", f"m_{ev}_{tag}_{src.ident}", src.width, src.ltype,
                          {"event": ev, "reader": meta, "source": src.ident})
            cap = self._unique(f"cap_{tag}_{src.ident}", self._used)
            if src.ltype:
                lines.append(f"  let {cap} : {src.ltype} := Hw.Mem.capture s.{old} s.{src.ident} {m}")
            else:
                lines.append(f"  let {cap} : BitVec {src.width} := Hw.capture s.{old} s.{src.ident} {m}")
            self._subst[id(src)] = cap
        for c in self._cone(el.roots):
            if not (self._cell_reads(c) & xs):
                continue
            names = {}
            for p, w in self.out_words[c.name].items():
                names[p] = self._unique(f"{w.ident}_{tag}", self._used)
            tname = self._unique(f"{self.tuple_name[c.name]}_{tag}", self._used) if c.name in self.tuple_name else None
            lines += self._emit_cell(c, names, tname)
            for p, w in self.out_words[c.name].items():
                self._subst[id(w)] = names[p]
        return lines

    # ------------------------------------------------------------ output

    def _structure(self, name: str, fields: list[Word], doc: str) -> list[str]:
        lines = [f"/-- {doc} -/", f"structure {name} where"]
        lines += [f"  {f.ident} : {f.lean_type}" for f in fields]
        # No DecidableEq: proofs use `=`, and deriving it for structures with
        # hundreds of fields (the AXI crossbar's Input has 652) times out.
        lines.append("  deriving Repr, Inhabited")
        return lines + [""]

    def emit(self) -> str:
        self.analyse()
        try:
            ev_fns: list[str] = []
            for ev, lvl, _, _ in self.events:
                ev_fns += self._event_fn(ev, lvl)
            out_lets = self._shared_lets([bits for _, bits, _ in self.outputs], set())
            out_rec = []
            for w, bits, _ in self.outputs:
                self._xctx(f"out#{w.ident}", f"out_{w.ident}")
                out_rec.append((w.ident, self.sig(bits)))
        except EngineError as e:
            self._fail(str(e))
            raise EngineError(self._report()) from None

        n_x, n_m = len(self.oracles), len(self.masks)
        n_ports = len(self.inputs) - n_x - n_m
        evs = ", ".join(f"`{self._port_of_level(w)}`" for _, w, _, _ in self.events) or "none"
        L = [
            "/-",
            f"  DUT model of Verilog module `{self.mod.name}`.",
            "  Generated by the Lean Chip Engine. Do not edit by hand; regenerate it.",
            "  Each netlist cell is one call to its Hw.Cells definition, a transcription of",
            f"  Yosys simlib.v (sha256 {cells.interface()['simlib_sha256'][:16]}…); nothing is guessed.",
            f"  Netlist: {self.source or '(unknown)'}",
            f"  Events:  {evs}. One `step` is one toggle of that input; a run is any",
            "           sequence of events. Their levels are part of State.",
            f"  Size:    {n_ports} data inputs, {len(self.flops)} registers, {len(self.mems)} memories, "
            f"{len(self.comb) - len(self.memrd_cells) - len(self.stateout)} combinational cells, {len(self.outputs)} outputs.",
        ]
        if n_x:
            L.append(f"  Undefined values: {n_x} `x_` input(s). Yosys defines these results as x,")
            L.append("  so they are free inputs: every proof must hold for every value.")
        if n_m:
            L.append(f"  Clock-domain crossings: {n_m} captured read(s), each with a free mask `m_...`")
            L.append(f"  and {len(self.shadows)} shadow field(s) `old_...`. With every mask all ones the")
            L.append("  model is the plain Verilog semantics (EVENT_MODEL.md).")
        if self.dropped:
            kinds = ", ".join(f"{t} ×{n}" for t, n in sorted(self.dropped.items()))
            L.append(f"  Dropped (no output ports, so no effect on any signal): {kinds}.")
        L += ["-/", "import Hw.Cells"]
        # Standard-cell libraries record their Lean module (gen_liberty.py); simlib cells live in Hw.Cells.
        libs = sorted({cells.info(c.type).get("module") or ".".join(cells.info(c.type)["lean"].split(".")[:2])
                       for c in self.comb + self.flops
                       if c.name not in self.memrd_cells and c.name not in self.stateout} - {"Hw.Cells"})
        L += [f"import {m}" for m in libs]
        if self.mems:
            L += ["import Hw.Mem"]
        if self.shadows:
            L += ["import Hw.Cdc"]
        L += [
            "set_option linter.unusedVariables false",
            "-- Each field's next value is one term with a nested `let` per cell of its cone",
            "-- (thousands for large chips). This only raises the elaborator's recursion limit.",
            "set_option maxRecDepth 100000",
            "-- Large generated definitions need more elaboration time; this is a resource limit only.",
            "set_option maxHeartbeats 4000000",
            "",
            f"namespace {self.namespace}",
            "",
        ]
        in_doc = "Inputs other than event inputs, held during one event."
        if n_x:
            in_doc += " `x_...`: undefined (x) cell results, left unconstrained."
        if n_m:
            in_doc += " `m_...`: crossing masks, left unconstrained."
        L += self._structure("Input", self.inputs, in_doc)
        L += self._structure("State", self.state_words,
                             "Event-input levels, registers, memories, clocked read ports, crossing shadows.")
        L += self._structure("Output", [w for w, _, _ in self.outputs], "Output ports.")
        L += ["/-- One constructor per event input; the event toggles it. -/", "inductive Event where"]
        L += [f"  | {ev}" for ev, _, _, _ in self.events]
        L += ["  deriving Repr, DecidableEq", ""]
        L += ev_fns
        L += ["/-- The state after one event. -/", "def step (s : State) (e : Event) (i : Input) : State :="]
        if self.events:
            L += ["  match e with"] + [f"  | .{ev} => on_{w.ident} s i" for ev, w, _, _ in self.events]
        else:
            L += ["  nomatch e"]
        L += [""]
        otypes = {w.ident: w.lean_type for w, _, _ in self.outputs}
        odefs, ocalls = self._split_defs("out", out_lets, [(k, otypes[k], v) for k, v in out_rec], "in a state")
        self.out_defs = {k: d for k, d in ocalls.items() if d}
        L += odefs
        L += ["/-- Output values in a state, each from its own definition. -/",
              "def rtlOut (s : State) (i : Input) : Output :="]
        vals = [(k, f"{ocalls[k]} s i" if ocalls[k] else v) for k, v in out_rec]
        if vals:
            L += ["  { " + vals[0][0] + " := " + vals[0][1]] + [f"    , {k} := {v}" for k, v in vals[1:]]
            L[-1] += " }"
        else:
            L += ["  {}"]
        L += ["", f"end {self.namespace}", ""]
        return "\n".join(L)

    def manifest(self) -> dict:
        """How the model's names relate to the netlist's ports (for test benches)."""
        kind = {id(w): "x" for w in self.oracles.values()} | {id(w): "mask" for w in self.masks.values()}
        mmeta = {id(w): self.mask_meta.get(k, {}) for k, w in self.masks.items()}
        shadow = {id(w): {"source": self._word_by_id(wid).ident, "event": ev} for (wid, ev), w in self.shadows.items()}
        cell_of = {id(w): name for name, w in self.reg_word.items()}  # register field -> its flop instance
        return {
            "module": self.mod.name,
            "namespace": self.namespace,
            "inputs": [{"field": w.ident, "width": w.width, "type": w.lean_type, "kind": kind.get(id(w), "port"),
                        "port": self.port_of_input.get(id(w)), **({"mask": mmeta[id(w)]} if id(w) in mmeta else {})}
                       for w in self.inputs],
            "events": [{"name": ev, "port": port, "bit": k} for ev, _, port, k in self.events],
            "outputs": [{"field": w.ident, "port": port, "width": w.width,
                         **({"def": self.out_defs[w.ident]} if w.ident in self.out_defs else {})}
                        for w, _, port in self.outputs],
            "nexts": self.nx_defs,  # event -> field -> definition of its value after that event
            "state": [{"field": w.ident, "type": w.lean_type, **({"shadow": shadow[id(w)]} if id(w) in shadow else {}),
                       **({"cell": cell_of[id(w)]} if id(w) in cell_of else {})}
                      for w in self.state_words],
        }


def compile_netlist(mod: Module, namespace: str | None = None, source: str | Path = "",
                    manifest: dict | None = None) -> str:
    """Netlist module in, Lean source text out. Raises EngineError on any problem.
    If `manifest` is a dict, it is filled with the port-to-field mapping."""
    em = Emitter(mod, namespace, str(source))
    text = em.emit()
    if manifest is not None:
        manifest.update(em.manifest())
    return text
