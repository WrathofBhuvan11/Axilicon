"""Value traces and invariant candidates (no Lean needed)."""

import sys
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
sys.path.insert(0, str(ROOT / "scripts"))

from lce import trace  # noqa: E402
import gen_invariant  # noqa: E402

MAN = {
    "inputs": [{"field": "rst_n", "port": "rst_n", "width": 1, "kind": "port"},
               {"field": "d", "port": "d", "width": 4, "kind": "port"},
               {"field": "m", "port": None, "width": 2, "kind": "mask", "type": "BitVec 2"}],
    "events": [{"name": "clk", "port": "clk", "bit": 0}],
    "state": [{"field": "a", "type": "BitVec 1"}, {"field": "w", "type": "BitVec 3"},
              {"field": "mem", "type": "Hw.Mem 2 2"}],
}


class TraceTests(unittest.TestCase):
    def test_signatures_pack_one_bit_per_step(self):
        tr = {"a": [1, 0, 1], "w": [0b101, 0b010, 0b111], "mem[0]": [0, 3, 1], "mem[1]": [2, 2, 2]}
        sig = trace.signatures(tr, MAN)
        self.assertEqual(sig[("field", "a")], 0b101)
        self.assertEqual(sig[("bit", "w", 0)], 0b101)
        self.assertEqual(sig[("bit", "w", 1)], 0b110)
        self.assertEqual(sig[("mem", "mem", 0, 1)], 0b010)
        self.assertEqual(sig[("mem", "mem", 1, 1)], 0b111)

    def test_constant_and_distinctive(self):
        self.assertTrue(trace.constant(0, 8))
        self.assertTrue(trace.constant(0xFF, 8))
        self.assertFalse(trace.distinctive(0b00010000, 8))
        self.assertTrue(trace.distinctive(0b1010101010, 10))

    def test_stimulus_holds_reset_then_releases(self):
        st = trace.stimulus(MAN, 50, seed=3, keep=0.5)
        self.assertEqual(len(st), 50)
        self.assertTrue(all(vals["rst_n"] == 0 for _, vals in st[:6]))
        self.assertGreater(sum(vals["rst_n"] for _, vals in st[6:]), 40)
        self.assertTrue(all(ev == ("clk", 0) for ev, _ in st))
        self.assertTrue(all(0 <= vals["d"] < 16 for _, vals in st))

    def test_stimulus_is_reproducible(self):
        self.assertEqual(trace.stimulus(MAN, 30, seed=7), trace.stimulus(MAN, 30, seed=7))


class CandidateTests(unittest.TestCase):
    def test_kinds(self):
        n = 12
        full = (1 << n) - 1
        x, y = 0b101100111010, 0b011011010110
        sig = {("field", "k0"): 0, ("field", "k1"): full,
               ("bit", "p", 0): x, ("bit", "q", 0): x,
               ("bit", "p", 1): full ^ x,
               ("bit", "g", 0): y, ("bit", "g", 1): x ^ y,
               ("mem", "m", 0, 0): x}
        kinds = {}
        for c in gen_invariant.candidates(sig, n):
            kinds.setdefault(c[0], []).append(c)
        self.assertIn(("const", ("field", "k0"), 0), kinds["const"])
        self.assertIn(("const", ("field", "k1"), 1), kinds["const"])
        self.assertIn(("eq", ("bit", "p", 0), ("bit", "q", 0)), kinds["eq"])
        self.assertEqual(len(kinds["neg"]), 1)
        self.assertEqual(len(kinds["xor"]), 1)
        self.assertFalse(any(("mem", "m", 0, 0) in c for c in sum(kinds.values(), [])))

    def test_props_are_lean(self):
        self.assertEqual(gen_invariant.prop(("const", ("field", "a"), 1)), "s.a = 1#1")
        self.assertEqual(gen_invariant.prop(("xor", ("bit", "g", 0), ("bit", "b", 0), ("bit", "b", 1))),
                         "s.g.extractLsb' 0 1 = s.b.extractLsb' 0 1 ^^^ s.b.extractLsb' 1 1")


if __name__ == "__main__":
    unittest.main()
