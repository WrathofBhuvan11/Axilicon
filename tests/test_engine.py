"""Engine unit tests:  python3 -m unittest discover tests"""

from __future__ import annotations

import copy
import json
import re
import tempfile
import unittest
from pathlib import Path

from lce import EngineError, compile_netlist, load

ROOT = Path(__file__).resolve().parents[1]
COUNTER = ROOT / "examples" / "counter" / "counter.handmade.json"


def counter_json() -> dict:
    return json.loads(COUNTER.read_text(encoding="utf-8-sig"))


def compile_dict(data: dict, top: str | None = None) -> str:
    with tempfile.TemporaryDirectory() as d:
        p = Path(d) / "n.json"
        p.write_text(json.dumps(data), encoding="utf-8")
        return compile_netlist(load(p, top), source=p.name)


def cells(data: dict) -> dict:
    return data["modules"]["counter"]["cells"]


class CounterTests(unittest.TestCase):
    def test_counter_model(self) -> None:
        out = compile_dict(counter_json())
        self.assertIn("namespace Dut.Counter", out)
        self.assertIn("structure State where\n  clk : BitVec 1\n  q : BitVec 4", out)  # clock level is State
        self.assertIn("structure Input where\n  rst : BitVec 1\n  en : BitVec 1", out)
        self.assertNotIn("clk :", out.split("structure Input")[1].split("structure State")[0])
        self.assertIn("inductive Event where\n  | clk", out)
        self.assertIn("| .clk => on_clk s i", out)
        # plain calls: simlib parameters, then inputs in port order
        self.assertIn("import Hw.Cells", out)
        self.assertIn("let add_1 : BitVec 32 := Hw.Cells.add false false 4 32 32 (s.q) "
                      "(0b0000000000000000000000000000000" "1#32)", out)
        self.assertIn("let mux_1 : BitVec 4 := Hw.Cells.mux 4 (s.q) (add_1.extractLsb' 0 4) (i.en)", out)
        self.assertIn("let mux_2 : BitVec 4 := Hw.Cells.mux 4 (mux_1) (0b0000#4) (i.rst)", out)
        # the flop gets the clock level before and after the toggle
        self.assertIn("let q_next : BitVec 4 := Hw.Cells.dff 4 true (s.clk) ((~~~s.clk)) (mux_2) (s.q)", out)
        self.assertIn("-- $add  counter.v:10.25-10.30", out)

    def test_no_semantics_in_python(self) -> None:
        """Output has no operators of its own, only Hw.Cells calls."""
        out = compile_dict(counter_json()).split("def on_clk")[1].split("def step")[0]
        for op in ("setWidth", " + ", "if ", "&&&", "|||"):
            self.assertNotIn(op, out)

    def test_output_is_deterministic(self) -> None:
        self.assertEqual(compile_dict(counter_json()), compile_dict(counter_json()))


def pmux_json() -> dict:
    """Counter with its first $mux replaced by a 2-way $pmux, S = {rst, en}."""
    d = counter_json()
    c = cells(d)["$procmux$4"]
    c["type"] = "$pmux"
    c["parameters"] = {"WIDTH": "00000000000000000000000000000100", "S_WIDTH": "00000000000000000000000000000010"}
    c["connections"] = {"A": [5, 6, 7, 8], "B": [9, 10, 11, 12, "0", "0", "0", "0"], "S": [4, 3], "Y": [41, 42, 43, 44]}
    return d


class PmuxTests(unittest.TestCase):
    """$pmux follows simlib; the x case is a free input."""

    def test_x_case_is_an_oracle_input(self) -> None:
        out = compile_dict(pmux_json())
        self.assertIn("x_pmux_1 : BitVec 4", out)
        # the free value is passed to Hw.Cells.pmux, not chosen
        self.assertIn("Hw.Cells.pmux 4 2 (s.q) ((0b0000#4) ++ (add_1.extractLsb' 0 4)) "
                      "((i.rst) ++ (i.en)) i.x_pmux_1", out)
        self.assertIn("Undefined values: 1 `x_` input(s)", out)

    def test_oracle_declared_once(self) -> None:
        out = compile_dict(pmux_json())
        self.assertEqual(out.count("x_pmux_1 : BitVec 4"), 1)


class FailClosedTests(unittest.TestCase):
    def assertStops(self, data: dict, *fragments: str) -> None:
        with self.assertRaises(EngineError) as cm:
            compile_dict(data)
        for f in fragments:
            self.assertIn(f, str(cm.exception))

    def test_unknown_cell(self) -> None:
        d = counter_json()
        cells(d)["$add$counter.v:10$2"]["type"] = "$frobnicate"
        self.assertStops(d, "unknown cell type $frobnicate")

    def test_refused_4_valued_cell(self) -> None:
        d = counter_json()
        cells(d)["$add$counter.v:10$2"]["type"] = "$eqx"
        self.assertStops(d, "$eqx is refused", "Refuse: 4-valued")

    def test_mixed_sign_pow_refused(self) -> None:
        d = counter_json()
        c = cells(d)["$add$counter.v:10$2"]
        c["type"] = "$pow"
        c["parameters"]["A_SIGNED"] = "1"
        self.assertStops(d, "$pow with A_SIGNED=1, B_SIGNED=0 is refused")

    def test_cell_without_outputs_is_dropped(self) -> None:
        d = counter_json()
        cells(d)["$assert$1"] = {"type": "$assert", "parameters": {}, "attributes": {},
                                 "port_directions": {}, "connections": {"A": [3], "EN": [4]}}
        out = compile_dict(d)
        self.assertIn("Dropped (no output ports, so no effect on any signal): $assert ×1", out)

    def test_submodule_instance(self) -> None:
        d = counter_json()
        cells(d)["$add$counter.v:10$2"]["type"] = "my_adder"
        self.assertStops(d, "flatten the design first")

    def test_async_reset_on_its_own_data_is_a_race(self) -> None:
        # rst is the async reset and also feeds the data: a race
        d = counter_json()
        c = cells(d)["$procdff$9"]
        c["type"] = "$adff"
        c["parameters"].update({"ARST_POLARITY": "1", "ARST_VALUE": "0000"})
        c["connections"]["ARST"] = [3]
        self.assertStops(d, "reads input rst", "race")

    def test_gated_clock_refused(self) -> None:
        d = counter_json()
        cells(d)["$procdff$9"]["connections"]["CLK"] = [41]      # driven by a $mux output
        self.assertStops(d, "driven by logic or a register")

    def test_latch_refused(self) -> None:
        d = counter_json()
        c = cells(d)["$procdff$9"]
        c["type"] = "$dlatch"
        c["parameters"] = {"WIDTH": "00000000000000000000000000000100", "EN_POLARITY": "1"}
        c["connections"] = {"EN": c["connections"]["CLK"], "D": c["connections"]["D"], "Q": c["connections"]["Q"]}
        self.assertStops(d, "$dlatch is refused", "latch")

    def test_missing_driver(self) -> None:
        d = counter_json()
        cells(d)["$procmux$4"]["connections"]["S"] = [999]
        self.assertStops(d, "net bit 999 has no driver")

    def test_tristate_constant(self) -> None:
        d = counter_json()
        cells(d)["$procmux$7"]["connections"]["B"] = ["z", "0", "0", "0"]
        self.assertStops(d, "tri-state")

    def test_width_mismatch(self) -> None:
        d = counter_json()
        cells(d)["$procmux$4"]["connections"]["S"] = [3, 4]
        self.assertStops(d, "port S is 2 bits, expected 1")

    def test_combinational_loop(self) -> None:
        d = counter_json()
        cells(d)["$procmux$4"]["connections"]["A"] = [41, 42, 43, 44]  # feeds itself
        self.assertStops(d, "combinational loop")

    def test_double_driver_still_refused_with_events(self) -> None:
        d = counter_json()
        d["modules"]["counter"]["ports"]["q2"] = {"direction": "input", "bits": [5]}  # input drives a wire
        self.assertStops(d, "has two drivers")


class EventModelTests(unittest.TestCase):
    """Async controls, falling edges, several clocks and crossings."""

    assertStops = FailClosedTests.assertStops

    def test_falling_edge(self) -> None:
        d = counter_json()
        cells(d)["$procdff$9"]["parameters"]["CLK_POLARITY"] = "0" * 32
        self.assertIn("Hw.Cells.dff 4 false (s.clk) ((~~~s.clk))", compile_dict(d))

    def test_async_reset(self) -> None:
        d = counter_json()
        d["modules"]["counter"]["ports"]["arst"] = {"direction": "input", "bits": [200]}
        c = cells(d)["$procdff$9"]
        c["type"] = "$adff"
        c["parameters"].update({"ARST_POLARITY": "0", "ARST_VALUE": "0101"})
        c["connections"]["ARST"] = [200]
        out = compile_dict(d)
        self.assertIn("inductive Event where\n  | clk\n  | arst", out)
        self.assertIn("Hw.Cells.adff 4 true false 5 (s.clk) ((~~~s.clk)) (s.arst) (s.arst)", out)   # in on_clk
        self.assertIn("Hw.Cells.adff 4 true false 5 (s.clk) (s.clk) (s.arst) ((~~~s.arst))", out)   # in on_arst

    def test_two_clocks_cross_with_a_free_choice(self) -> None:
        d = counter_json()
        m = d["modules"]["counter"]
        m["ports"]["clk2"] = {"direction": "input", "bits": [100]}
        extra = copy.deepcopy(cells(d)["$procdff$9"])
        extra["connections"] = {"CLK": [100], "D": [5, 6, 7, 8], "Q": [101, 102, 103, 104]}
        cells(d)["$procdff$10"] = extra
        out = compile_dict(d)
        self.assertIn("inductive Event where\n  | clk\n  | clk2", out)
        self.assertIn("import Hw.Cdc", out)
        self.assertIn("old_q_clk2 : BitVec 4", out)
        self.assertIn("Hw.capture s.old_q_clk2 s.q i.m_clk2_", out)  # old or new per bit
        # q's own clock: the shadow takes q's value before each rising edge
        self.assertIn("old_q_clk2 := Hw.trackClk (Hw.Cells.rose true (s.clk) ((~~~s.clk))) s.old_q_clk2 s.q", out)
        self.assertNotIn("old_q_clk ", out)                       # own clock: no crossing

    def test_crossing_source_on_a_falling_edge(self) -> None:
        # q clocks on the falling edge of clk: only that toggle settles the shadow
        d = counter_json()
        m = d["modules"]["counter"]
        m["ports"]["clk2"] = {"direction": "input", "bits": [100]}
        cells(d)["$procdff$9"]["parameters"]["CLK_POLARITY"] = "0"
        extra = copy.deepcopy(cells(d)["$procdff$9"])
        extra["parameters"]["CLK_POLARITY"] = "1"
        extra["connections"] = {"CLK": [100], "D": [5, 6, 7, 8], "Q": [101, 102, 103, 104]}
        cells(d)["$procdff$10"] = extra
        out = compile_dict(d)
        self.assertIn("old_q_clk2 := Hw.trackClk (Hw.Cells.rose false (s.clk) ((~~~s.clk))) s.old_q_clk2 s.q", out)

    def test_crossing_source_with_async_reset(self) -> None:
        # q has a clock and an async reset, clk2 reads it. An active clock edge
        # settles earlier changes (trackClk); the reset does not (track).
        d = counter_json()
        m = d["modules"]["counter"]
        m["ports"]["clk2"] = {"direction": "input", "bits": [100]}
        m["ports"]["arst"] = {"direction": "input", "bits": [200]}
        c = cells(d)["$procdff$9"]
        extra = copy.deepcopy(c)
        extra["connections"] = {"CLK": [100], "D": [5, 6, 7, 8], "Q": [101, 102, 103, 104]}
        cells(d)["$procdff$10"] = extra
        c["type"] = "$adff"
        c["parameters"].update({"ARST_POLARITY": "0", "ARST_VALUE": "0101"})
        c["connections"]["ARST"] = [200]
        out = compile_dict(d)
        self.assertIn("old_q_clk2 := Hw.trackClk (Hw.Cells.rose true (s.clk) ((~~~s.clk))) s.old_q_clk2 s.q", out)
        self.assertRegex(out, r"def nx_arst__old_q_clk2 [^\n]*\n(?:  [^\n]*\n)*  Hw\.track s\.old_q_clk2 s\.q \([A-Za-z0-9_]+\)\n")

    def test_double_driver(self) -> None:
        d = counter_json()
        cells(d)["$procmux$7"]["connections"]["Y"] = [41, 42, 43, 44]
        self.assertStops(d, "has two drivers")


class XConstantTests(unittest.TestCase):
    """An `x` constant becomes a free input, never a value."""

    def test_x_bits_become_a_free_input(self) -> None:
        d = counter_json()
        cells(d)["$procmux$7"]["connections"]["B"] = ["x", "x", "0", "0"]
        out = compile_dict(d)
        self.assertIn("x_mux_2 : BitVec 2", out)              # one field for the 2-bit x run
        self.assertIn("(0b00#2) ++ (i.x_mux_2)", out)
        self.assertNotIn("0b0000#4", out)

    def test_separate_x_runs_are_independent(self) -> None:
        d = counter_json()
        cells(d)["$procmux$7"]["connections"]["B"] = ["x", "0", "x", "0"]
        out = compile_dict(d)
        self.assertIn("x_mux_2 : BitVec 1", out)
        self.assertIn("x_mux_2_1 : BitVec 1", out)


def mem_module(nwr: int = 1, rd_clocked: bool = False, abits: int = 3, size: int = 8, **over) -> dict:
    """One-memory module, 8 bits wide.

    Nets: clk=2; write port j has we=10+j, wa=[20+3j..], wd=[40+8j..]; ra=[60..];
    q=[80..87]. Keyword args override parameters (ints) or connections (lists).
    """
    ports = {"clk": {"direction": "input", "bits": [2]}}
    wr_en, wr_addr, wr_data, wr_clk = [], [], [], []
    for j in range(nwr):
        we, wa, wd = 10 + j, list(range(20 + 3 * j, 23 + 3 * j)), list(range(40 + 8 * j, 48 + 8 * j))
        ports[f"we{j}"] = {"direction": "input", "bits": [we]}
        ports[f"wa{j}"] = {"direction": "input", "bits": wa}
        ports[f"wd{j}"] = {"direction": "input", "bits": wd}
        wr_en += [we] * 8
        wr_addr += wa + ["0"] * (abits - 3)
        wr_data += wd
        wr_clk.append(2)
    ra = list(range(60, 63))
    ports["ra"] = {"direction": "input", "bits": ra}
    ports["q"] = {"direction": "output", "bits": list(range(80, 88))}
    params = {"MEMID": "\\mem", "SIZE": size, "WIDTH": 8, "ABITS": abits, "OFFSET": 0,
              "RD_PORTS": 1, "WR_PORTS": nwr, "INIT": "x" * (8 * size),
              "RD_CLK_ENABLE": int(rd_clocked), "RD_CLK_POLARITY": 1, "RD_TRANSPARENCY_MASK": 0,
              "RD_COLLISION_X_MASK": 0, "RD_WIDE_CONTINUATION": 0, "RD_CE_OVER_SRST": 0,
              "WR_CLK_ENABLE": 2 ** nwr - 1, "WR_CLK_POLARITY": 2 ** nwr - 1, "WR_PRIORITY_MASK": 0,
              "WR_WIDE_CONTINUATION": 0}
    conns = {"RD_CLK": [2] if rd_clocked else ["x"], "RD_EN": ["1"], "RD_ARST": ["0"], "RD_SRST": ["0"],
             "RD_ADDR": ra + ["0"] * (abits - 3), "RD_DATA": list(range(80, 88)),
             "WR_CLK": wr_clk, "WR_EN": wr_en, "WR_ADDR": wr_addr, "WR_DATA": wr_data}
    for k, v in over.items():
        (conns if isinstance(v, list) else params)[k] = v
    cell = {"type": "$mem_v2", "parameters": params, "attributes": {"src": "mem.v:1"},
            "port_directions": {}, "connections": conns}
    netnames = {n: {"hide_name": 0, "bits": p["bits"]} for n, p in ports.items()}
    return {"modules": {"m": {"ports": ports, "cells": {"$mem$1": cell}, "netnames": netnames}}}


class MemoryTests(unittest.TestCase):
    """$mem_v2 follows simlib; x cases are free inputs; undefined cases are refused."""

    def assertStops(self, data: dict, *fragments: str) -> None:
        with self.assertRaises(EngineError) as cm:
            compile_dict(data)
        for f in fragments:
            self.assertIn(f, str(cm.exception))

    def test_combinational_read_and_write(self) -> None:
        out = compile_dict(mem_module())
        self.assertIn("import Hw.Mem", out)
        self.assertIn("mem : Hw.Mem 8 8", out)
        self.assertIn("Hw.Mem.read s.mem (i.ra) (Hw.inRange _ (by decide))", out)
        self.assertIn("Hw.Mem.write s.mem (i.wa0) (Hw.inRange _ (by decide)) (i.wd0)", out)

    def test_clocked_transparent_read(self) -> None:
        out = compile_dict(mem_module(rd_clocked=True, RD_TRANSPARENCY_MASK=1))
        self.assertIn("q : BitVec 8", out.split("structure State")[1].split("structure Output")[0])
        self.assertIn("Hw.bypass (Hw.Mem.read s.mem (i.ra)", out)
        self.assertIn("transparent to write port 0", out)

    def test_clocked_read_without_transparency_reads_old_value(self) -> None:
        out = compile_dict(mem_module(rd_clocked=True))
        self.assertIn("let q_next : BitVec 8 := if fires_clk_rise then Hw.Mem.read s.mem (i.ra)", out)
        self.assertNotIn("Hw.bypass", out)

    def test_collision_x_read_is_free(self) -> None:
        out = compile_dict(mem_module(rd_clocked=True, RD_COLLISION_X_MASK=1))
        self.assertIn("x_q_w0 : BitVec 8", out)

    def test_two_writes_no_priority_collide_to_free_input(self) -> None:
        out = compile_dict(mem_module(nwr=2))
        self.assertIn("x_mem_w0_w1 : BitVec 8", out)
        self.assertIn("Hw.Mem.collide", out)

    def test_different_constant_addresses_never_collide(self) -> None:
        out = compile_dict(mem_module(nwr=2, WR_ADDR=["1", "0", "0", "0", "1", "0"]))   # addresses 1 and 2
        self.assertNotIn("collide", out)

    def test_refuse_offset(self) -> None:
        self.assertStops(mem_module(OFFSET=1), "OFFSET")

    def test_refuse_possible_out_of_range(self) -> None:
        d = mem_module(abits=4)                                   # 4 live address bits, 8 words
        cells_ = d["modules"]["m"]["cells"]["$mem$1"]["connections"]
        cells_["RD_ADDR"] = list(range(60, 63)) + [10]            # top bit driven by a real net
        self.assertStops(d, "can exceed SIZE 8")

    def test_refuse_read_reset(self) -> None:
        self.assertStops(mem_module(RD_ARST=[10]), "RD_ARST")

    def test_refuse_unclocked_write(self) -> None:
        self.assertStops(mem_module(WR_CLK_ENABLE=0), "unclocked write port")

    def test_falling_edge_write(self) -> None:
        out = compile_dict(mem_module(WR_CLK_POLARITY=0))
        self.assertIn("Hw.Cells.rose false (s.clk) (~~~s.clk)", out)
        self.assertIn("if fires_clk_fall then Hw.Mem.write s.mem", out)

    def test_refuse_priority_mask(self) -> None:
        self.assertStops(mem_module(nwr=2, WR_PRIORITY_MASK=4), "WR_PRIORITY_MASK")

    def test_refuse_transparent_and_collision(self) -> None:
        self.assertStops(mem_module(rd_clocked=True, RD_TRANSPARENCY_MASK=1, RD_COLLISION_X_MASK=1),
                         "both transparent and collision-x")

    def second_clock(self, **over) -> dict:
        d = mem_module(**over)
        d["modules"]["m"]["ports"]["clk2"] = {"direction": "input", "bits": [3]}
        d["modules"]["m"]["cells"]["$mem$1"]["connections"]["WR_CLK"] = [3]
        d["modules"]["m"]["cells"]["$mem$1"]["parameters"]["RD_CLK_ENABLE"] = 1
        d["modules"]["m"]["cells"]["$mem$1"]["connections"]["RD_CLK"] = [2]
        return d

    def test_read_in_another_clock_domain_is_a_crossing(self) -> None:
        out = compile_dict(self.second_clock())
        self.assertIn("old_mem_clk : Hw.Mem 8 8", out)
        self.assertIn("Hw.Mem.capture s.old_mem_clk s.mem i.m_clk_q_7_mem", out)
        self.assertIn("m_clk_q_7_mem : Hw.Mem 8 8", out)                            # one mask per reading bit
        self.assertIn("old_mem_clk := nx_clk2__old_mem_clk s i", out)              # clk2 writes mem
        self.assertRegex(out, r"def nx_clk2__old_mem_clk [^\n]*\n(?:  [^\n]*\n)*  Hw\.trackClk \(fires_clk2_rise\) s\.old_mem_clk s\.mem\n")
        self.assertIn("old_mem_clk := s.mem", out)                                  # clk reads it

    def shadow_updates(self, out: str) -> dict[str, str]:
        return dict(re.findall(r"def nx_(\w+)__old_mem_clk [^\n]*\n(?:  [^\n]*\n)*  (Hw\.\S+) ", out))

    def test_two_write_clocks_keep_each_others_fresh_writes(self) -> None:
        d = self.second_clock(nwr=2)
        d["modules"]["m"]["ports"]["clk3"] = {"direction": "input", "bits": [4]}
        d["modules"]["m"]["cells"]["$mem$1"]["connections"]["WR_CLK"] = [3, 4]
        self.assertEqual(self.shadow_updates(compile_dict(d)), {"clk2": "Hw.Mem.track", "clk3": "Hw.Mem.track"})

    def test_two_write_ports_on_one_clock(self) -> None:
        for polarity, rule in ((3, "Hw.trackClk"), (1, "Hw.Mem.track")):  # same edge, both edges
            d = self.second_clock(nwr=2, WR_CLK_POLARITY=polarity)
            d["modules"]["m"]["cells"]["$mem$1"]["connections"]["WR_CLK"] = [3, 3]
            self.assertEqual(self.shadow_updates(compile_dict(d)), {"clk2": rule})

    def test_refuse_transparency_across_clocks(self) -> None:
        self.assertStops(self.second_clock(RD_TRANSPARENCY_MASK=1), "another clock edge")


def gate_netlist(cells_: dict, out_bits: list) -> dict:
    """A one-module gate netlist with output port y."""
    return {"modules": {"t": {
        "ports": {"y": {"direction": "output", "bits": out_bits}},
        "cells": cells_,
        "netnames": {"y": {"bits": out_bits, "hide_name": 0}}}}}


class OpenPinTests(unittest.TestCase):
    """Unconnected pins: outputs tied off, inputs refused."""

    def test_open_output_is_tied_off(self) -> None:
        # conb_1 used only for LO, as LibreLane writes tie cells.
        data = gate_netlist({"tie": {"type": "sky130_fd_sc_hd__conb_1", "parameters": {},
                                     "port_directions": {"HI": "output", "LO": "output"},
                                     "connections": {"LO": [2]}}}, [2])
        out = compile_dict(data)
        self.assertIn("conb_1", out)

    def test_open_input_is_refused(self) -> None:
        data = gate_netlist({"u": {"type": "sky130_fd_sc_hd__inv_1", "parameters": {},
                                   "port_directions": {"A": "input", "Y": "output"},
                                   "connections": {"Y": [2]}}}, [2])
        with self.assertRaises(EngineError) as cm:
            compile_dict(data)
        self.assertIn("has no connection A", str(cm.exception))


def clocked_netlist(clock_cells: dict, clk_pin_net: int) -> dict:
    """sky130 dfxtp_1 whose CLK is net `clk_pin_net`; clk=2, d=3, q=4."""
    cells_ = dict(clock_cells)
    cells_["ff"] = {"type": "sky130_fd_sc_hd__dfxtp_1", "parameters": {},
                    "port_directions": {"CLK": "input", "D": "input", "Q": "output"},
                    "connections": {"CLK": [clk_pin_net], "D": [3], "Q": [4]}}
    return {"modules": {"t": {
        "ports": {"clk": {"direction": "input", "bits": [2]}, "d": {"direction": "input", "bits": [3]},
                  "q": {"direction": "output", "bits": [4]}},
        "cells": cells_,
        "netnames": {"clk": {"bits": [2], "hide_name": 0}, "d": {"bits": [3], "hide_name": 0},
                     "q": {"bits": [4], "hide_name": 0}}}}}


def one_input(typ: str, a: int, y: int, out: str = "X") -> dict:
    return {"type": typ, "parameters": {}, "port_directions": {"A": "input", out: "output"},
            "connections": {"A": [a], out: [y]}}


class ClockTreeTests(unittest.TestCase):
    """Clock pins behind buffer/inverter chains (clock trees)."""

    def flop_line(self, out: str) -> str:
        return next(ln for ln in out.splitlines() if "dfxtp_1 " in ln and ":=" in ln)

    def test_buffer_chain_is_the_input_clock(self) -> None:
        direct = compile_dict(clocked_netlist({}, 2))
        buffered = compile_dict(clocked_netlist({
            "b1": one_input("sky130_fd_sc_hd__clkbuf_1", 2, 10),
            "b2": one_input("sky130_fd_sc_hd__clkbuf_4", 10, 11)}, 11))
        self.assertIn("inductive Event where\n  | clk", buffered)
        self.assertEqual(self.flop_line(direct), self.flop_line(buffered))

    def test_inverter_flips_the_edge(self) -> None:
        out = compile_dict(clocked_netlist({
            "i1": one_input("sky130_fd_sc_hd__clkinv_1", 2, 10, out="Y")}, 10))
        line = self.flop_line(out)
        self.assertIn("(~~~s.clk)", line)                 # old level, inverted
        self.assertIn("(~~~(~~~s.clk))", line)            # new level, inverted

    def test_unconnected_physical_cells_are_dropped(self) -> None:
        cells_ = {"FILLER_0": {"type": "sky130_fd_sc_hd__fill_1", "parameters": {},
                               "port_directions": {}, "connections": {}},
                  "TAP_0": {"type": "sky130_fd_sc_hd__tapvpwrvgnd_1", "parameters": {},
                            "port_directions": {}, "connections": {}}}
        out = compile_dict(clocked_netlist(cells_, 2))
        self.assertIn("sky130_fd_sc_hd__fill_1 ×1", out)
        # a connected unknown module is still refused
        bad = clocked_netlist({"m": {"type": "mystery_cell", "parameters": {},
                                     "port_directions": {"A": "input"}, "connections": {"A": [3]}}}, 2)
        with self.assertRaises(EngineError):
            compile_dict(bad)

    def test_logic_in_clock_path_is_refused(self) -> None:
        gated = clocked_netlist({"g": {"type": "sky130_fd_sc_hd__nand2_1", "parameters": {},
                                       "port_directions": {"A": "input", "B": "input", "Y": "output"},
                                       "connections": {"A": [2], "B": [3], "Y": [10]}}}, 10)
        with self.assertRaises(EngineError) as cm:
            compile_dict(gated)
        self.assertIn("buffer/inverter chain", str(cm.exception))


def _gen_liberty():
    import importlib.util
    spec = importlib.util.spec_from_file_location("gen_liberty", ROOT / "scripts" / "gen_liberty.py")
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


TINY_LIB = """library (tiny_tt) {
  cell (zz_lib__nand2_1) {
    pin (A) { direction : input; }
    pin (in) { direction : input; }
    pin (Y) { direction : output; function : "!(A&in)"; }
  }
  cell (zz_lib__dfrtp_1) {
    ff ("IQ","IQ_N") { clocked_on : "CLK"; next_state : "D"; clear : "!RESET_B"; }
    pin (CLK) { direction : input; }
    pin (D) { direction : input; }
    pin (RESET_B) { direction : input; }
    pin (Q) { direction : output; function : "IQ"; }
  }
  cell (zz_lib__dlxtp_1) {
    latch ("IQ","IQ_N") { enable : "GATE"; data_in : "D"; }
    pin (GATE) { direction : input; }
    pin (D) { direction : input; }
    pin (Q) { direction : output; function : "IQ"; }
  }
  cell (zz_lib__ebufn_1) {
    pin (A) { direction : input; }
    pin (TE_B) { direction : input; }
    pin (Z) { direction : output; function : "A"; three_state : "TE_B"; }
  }
  cell (zz_lib__decap_3) { pin (VPWR) { direction : inout; } }
}
"""


class LibertyTests(unittest.TestCase):
    """gen_liberty.py on a made-up library."""

    def setUp(self) -> None:
        self.g = _gen_liberty()
        self.lib = self.g.parse(TINY_LIB)
        self.cells = {c.args[0]: c for c in self.lib.sub("cell")}

    def build(self, name: str):
        return self.g.build_cell(self.cells[name], "zz_lib__", "zz_lib")

    def test_prefix_from_library_name(self) -> None:
        self.assertEqual(self.g.common_prefix(list(self.cells), "zz_lib"), "zz_lib__")
        self.assertEqual(self.g.common_prefix(["sg13g2_and2_1", "sg13g2_inv_1"], "sg13g2_stdcell"), "sg13g2_")
        self.assertEqual(self.g.common_prefix(["a", "b"], "x"), "")

    def test_logic_cell_and_keyword_pin(self) -> None:
        e, lines = self.build("zz_lib__nand2_1")
        self.assertEqual((e["status"], e["lean"]), ("Lean", "Hw.zz_lib.nand2_1"))
        self.assertIn("def nand2_1 (A «in» : BitVec 1) : BitVec 1 :=", "\n".join(lines))
        self.assertIn("(~~~(A &&& «in»))", "\n".join(lines))

    def test_flop(self) -> None:
        e, lines = self.build("zz_lib__dfrtp_1")
        self.assertEqual(e["edge_ports"], ["CLK", "RESET_B"])
        self.assertEqual(e["state_outputs"], {"Q": "Hw.zz_lib.dfrtp_1_Q"})
        self.assertIn("(CLK_OLD CLK : BitVec 1) (D : BitVec 1) (RESET_B_OLD RESET_B : BitVec 1) (IQ : BitVec 1)",
                      "\n".join(lines))

    def test_refusals(self) -> None:
        self.assertEqual(self.build("zz_lib__dlxtp_1")[0]["status"], "Refuse: latch")
        self.assertEqual(self.build("zz_lib__ebufn_1")[0]["status"], "Refuse: tri-state")
        self.assertEqual(self.build("zz_lib__decap_3")[0]["status"], "Drop: no outputs")

    def test_corner_signature_sees_function_change(self) -> None:
        other = self.g.parse(TINY_LIB.replace('"!(A&in)"', '"!(A|in)"'))
        a = self.g.signature(self.cells["zz_lib__nand2_1"])
        b = self.g.signature({c.args[0]: c for c in other.sub("cell")}["zz_lib__nand2_1"])
        self.assertNotEqual(a, b)
        timing = self.g.parse(TINY_LIB.replace("direction : input; }", "direction : input; capacitance : 0.002; }"))
        c = self.g.signature({c.args[0]: c for c in timing.sub("cell")}["zz_lib__nand2_1"])
        self.assertEqual(a, c)  # timing is ignored

    def test_librelane_config(self) -> None:
        cfg = {"STD_CELL_LIBRARY": "zz_lib", "DEFAULT_CORNER": "nom_tt_025C",
               "LIB": {"*_tt_025C": ["/p/zz_lib__tt.lib"], "*_ss_100C": ["/p/zz_lib__ss.lib", "/p/macro_ss.lib"]},
               "CELL_VERILOG_MODELS": ["/p/prim.v", "/p/zz_lib.v"], "SYNTH_EXCLUDED_CELL_FILE": "/p/no_synth.cells",
               "PNR_EXCLUDED_CELL_FILE": None, "EXTRA_EXCLUDED_CELLS": ["zz_lib__dl*"], "PDK": "zzA"}
        with tempfile.TemporaryDirectory() as d:
            p = Path(d) / "resolved.json"
            p.write_text(json.dumps(cfg), encoding="utf-8")
            r = self.g.from_librelane(str(p))
        self.assertEqual(r["lib"], "/p/zz_lib__tt.lib")
        self.assertEqual(r["corners"], ["/p/zz_lib__ss.lib", "/p/zz_lib__tt.lib"])  # macro Liberty excluded
        self.assertEqual(r["extra_excluded"], ["zz_lib__dl*"])


if __name__ == "__main__":
    unittest.main()
