"""What counts as a passed proof, and the cache key (no Lean needed)."""

import sys
import tempfile
import unittest
from pathlib import Path
from unittest import mock

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))

from lce import proofkit as pk  # noqa: E402


class Folder(unittest.TestCase):
    def setUp(self) -> None:
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.dir = Path(tmp.name)

    def file(self, name: str, data: bytes) -> Path:
        p = self.dir / name
        p.parent.mkdir(parents=True, exist_ok=True)
        p.write_bytes(data)
        return p


class AxiomTests(Folder):
    def verdict(self, text: str) -> tuple[bool, str]:
        return pk.axioms(self.file("a.log", text.encode()))

    def test_accepted(self) -> None:
        self.assertEqual(self.verdict("'t' does not depend on any axioms"), (True, "standard"))
        self.assertEqual(self.verdict("'t' depends on axioms: [propext,\n Classical.choice,\n Quot.sound]"),
                         (True, "standard"))
        self.assertEqual(self.verdict("'t' depends on axioms: [propext, x.cut_1._native.bv_decide.ax_1_14]"),
                         (True, "standard + bv_decide"))

    def test_sorry_fails(self) -> None:
        self.assertEqual(self.verdict("'t' depends on axioms: [propext, sorryAx]"), (False, "uses sorry"))
        self.assertEqual(self.verdict("A.lean:1:8: warning: declaration uses 'sorry'\n"
                                      "'t' does not depend on any axioms"), (False, "uses sorry"))

    def test_missing_report_fails(self) -> None:
        self.assertEqual(self.verdict(""), (False, "no axiom report"))

    def test_unknown_axiom_fails_in_any_report(self) -> None:
        self.assertEqual(self.verdict("'t' depends on axioms: [propext]\n'u' depends on axioms: [propext, cheat]"),
                         (False, "extra axioms: cheat"))


class DigestTests(Folder):
    def test_line_endings_do_not_count(self) -> None:
        a, b = self.file("a/M.lean", b"x\ny\n"), self.file("b/M.lean", b"x\r\ny\r\n")
        self.assertEqual(pk.digest([a]), pk.digest([b]))

    def test_content_names_and_options_count(self) -> None:
        a, b = self.file("a/M.lean", b"x"), self.file("a/N.lean", b"x")
        self.assertEqual(len({pk.digest([a]), pk.digest([b]), pk.digest([a], "inv"), pk.digest([a.parent])}), 4)

    def test_folder_order_is_by_text(self) -> None:
        self.file("d/b.lean", b"1")
        self.file("d/B4.lean", b"2")
        with mock.patch.object(pk.Path, "rglob", lambda p, e: iter(
                [p / "b.lean", p / "B4.lean"] if e == "*.lean" else [])):
            one = pk.digest([self.dir / "d"])
        with mock.patch.object(pk.Path, "rglob", lambda p, e: iter(
                [p / "B4.lean", p / "b.lean"] if e == "*.lean" else [])):
            self.assertEqual(pk.digest([self.dir / "d"]), one)

    def test_missing_file_is_skipped(self) -> None:
        self.assertEqual(pk.digest([self.dir / "none.json"]), pk.digest([]))


class BuildTests(Folder):
    def test_builds_library_and_models(self) -> None:
        done = mock.Mock(returncode=1, stdout="", stderr="error: Hw.MemProof")
        with mock.patch.object(pk.subprocess, "run", return_value=done) as run:
            self.assertFalse(pk.build(self.dir, ["x.rtl_lean.Rtl"], self.dir / "build.log"))
        cmd = run.call_args[0][0]
        self.assertEqual(cmd[:2], ["lake", "build"])
        for m in ("Hw.MemProof", "Hw.PmuxProof", "Hw.Invariant", "x.rtl_lean.Rtl"):
            self.assertIn(m, cmd)


if __name__ == "__main__":
    unittest.main()
