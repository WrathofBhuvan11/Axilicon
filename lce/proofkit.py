"""Helpers shared by the proof generators: cone reading, the simp set, compiling.

A module is not compiled again when its .olean is newer than its source and imports and
its last log has no error, so an interrupted run resumes. `REUSE = False` turns this off."""

from __future__ import annotations

import hashlib
import re
import subprocess
import sys
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

HW_SIMP = ("hw_unfold, Hw.selFrom, Hw.reduceMaxNat, Nat.reduceMul, Hw.Mem.read, Hw.Mem.at_write, "
           "Hw.Mem.collide, Hw.bypass, Hw.merge, Hw.capture, Hw.track, Hw.trackClk, Hw.Mem.capture, "
           "Hw.Mem.track, Bool.false_and, Bool.and_false, Bool.true_and, Bool.and_true, "
           "↓reduceIte, Hw.Mem.at_ite, Hw.Mem.at_cond, Hw.Mem.at_set, Hw.Mem.at_mk, List.getD_cons_succ, "
           "List.getD_cons_zero, Hw.Mem.getElem_eq_at, Hw.Mem.getElem_fin_eq_at, BitVec.toNat_ofNat, "
           "Nat.reducePow, Nat.reduceMod{more}, Vector.getElem_set, Vector.getElem_ofFn, Vector.getElem_mk, "
           "Hw.Mem.getElem_toNat, Hw.Mem.muxFrom, Nat.reduceAdd, Hw.toNat_eq_lit, Hw.lit_eq_toNat, "
           "dite_true, dite_false")

IMPORTS = ["import Hw.Invariant", "import Hw.CellsUnfold", "import Hw.MemProof", "import Hw.PmuxProof",
           "import Hw.Norm", "import Std.Tactic.BVDecide"]

OPTIONS = ["set_option maxRecDepth 100000", "set_option maxHeartbeats 0",
           "set_option linter.unusedSimpArgs false", "set_option linter.unusedVariables false"]

STANDARD_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
SAT_AXIOM = re.compile(r"\._native\.bv_decide\.ax_[0-9_]+$")

FIELD = re.compile(r"\bs\.([A-Za-z_][A-Za-z0-9_']*)")
IMPORT = re.compile(r"^import (\S+)", re.M)
ENGINE_LIB = Path(__file__).resolve().parents[1] / "lean" / ".lake" / "build" / "lib" / "lean"
REUSE = True


def write_if_changed(path: Path, text: str) -> bool:
    """Write `text` unless the file already holds it. True if written."""
    if path.exists() and path.read_text(encoding="utf-8") == text:
        return False
    path.write_text(text, encoding="utf-8", newline="\n")
    return True


def digest(paths: list[Path], extra: str = "") -> str:
    """Hash of the files, and of the .lean and .py files of folders, in the order given.
    The same on every system: names sort by their text and line endings do not count."""
    h = hashlib.sha256(extra.encode())
    for p in paths:
        if not p.exists():
            continue
        files = [p] if p.is_file() else sorted((f for e in ("*.lean", "*.py") for f in p.rglob(e)),
                                               key=lambda f: f.relative_to(p).as_posix())
        for f in files:
            data = f.read_bytes().replace(b"\r\n", b"\n")
            h.update(f"{f.name}:{len(data)}:".encode() + data)
    return h.hexdigest()


def axioms(log: Path) -> tuple[bool, str]:
    """Read the `#print axioms` reports in a log: (acceptable, summary). Acceptable means
    there is a report, no `sorry`, and only Lean's standard axioms and SAT certificates."""
    t = log.read_text(encoding="utf-8", errors="replace")
    if "sorryAx" in t or re.search(r"declaration uses .?sorry", t):
        return False, "uses sorry"
    lists = re.findall(r"depends on axioms: \[([^\]]*)\]", t)
    if not lists and "does not depend on any axioms" not in t:
        return False, "no axiom report"
    used = {a.strip() for x in lists for a in x.split(",") if a.strip()}
    sat = {a for a in used if SAT_AXIOM.search(a)}
    other = sorted(used - sat - STANDARD_AXIOMS)
    if other:
        return False, f"extra axioms: {', '.join(other[:5])}"
    return True, "standard" + (" + bv_decide" if sat else "")


def build(root: Path, modules: list[str], log: Path) -> bool:
    """Bring `modules` and the library modules the proofs import up to date. Compiling a
    proof reads their compiled files and never rebuilds them."""
    libs = [m for x in IMPORTS if (m := x.split()[1]).startswith("Hw.")]
    p = subprocess.run(["lake", "build", *libs, *modules], cwd=root, capture_output=True, text=True,
                       encoding="utf-8", errors="replace")
    log.parent.mkdir(parents=True, exist_ok=True)
    log.write_text(p.stdout + p.stderr, encoding="utf-8")
    return p.returncode == 0


def olean(root: Path, module: str) -> Path | None:
    """The compiled module, in the chips package or the engine's library."""
    rel = Path(*module.split(".")).with_suffix(".olean")
    for base in (Path(root) / ".lake" / "build" / "lib" / "lean", ENGINE_LIB):
        if (base / rel).exists():
            return base / rel
    return None


def up_to_date(root: Path, module: str, log: Path) -> bool:
    """Compiled, newer than its source and imports, and its last log has no error."""
    src, out = module_path(root, module), olean(root, module)
    if out is None or not log.exists() or not src.exists():
        return False
    if re.search(r": error", log.read_text(encoding="utf-8", errors="replace")):
        return False
    t = out.stat().st_mtime
    if src.stat().st_mtime > t:
        return False
    for m in IMPORT.findall(src.read_text(encoding="utf-8")):
        o = olean(root, m)
        if o is not None and o.stat().st_mtime > t:
            return False
    return True


def module_path(root: Path, module: str) -> Path:
    return Path(root) / Path(*module.split(".")).with_suffix(".lean")


def sources(root: Path, module: str) -> list[Path]:
    """The module's file and every file it imports from the chips or the engine library."""
    seen, todo, out = set(), [module], []
    while todo:
        m = todo.pop()
        if m in seen:
            continue
        seen.add(m)
        lib = ENGINE_LIB.parents[3] if m.split(".")[0] == "Hw" else Path(root)
        p = lib / Path(*m.split(".")).with_suffix(".lean")
        if p.exists():
            out.append(p)
            todo += IMPORT.findall(p.read_text(encoding="utf-8"))
    return sorted(out, key=lambda p: p.as_posix())


def cones(path: Path) -> dict[str, set[str]]:
    """Per definition `def x (s : State) ...` of a generated model: the state fields it reads."""
    out: dict[str, set[str]] = {}
    if not path.exists():
        return out
    name, body = None, []
    for line in path.read_text(encoding="utf-8").splitlines() + ["def __end"]:
        if line.startswith(("def ", "/--", "end ", "theorem ", "abbrev ", "structure ", "inductive ")):
            if name is not None:
                out[name] = set(FIELD.findall("\n".join(body)))
            m = re.match(r"def (\S+) \(s : State\)", line)
            name, body = (m.group(1) if m else None), []
        elif name is not None:
            body.append(line)
    return out


def onrefs(path: Path) -> dict[tuple[str, str], set[str]]:
    """Fields that `on_<event>` assigns directly (e.g. `old_x_e := s.x`), with the fields
    each assignment reads."""
    out: dict[tuple[str, str], set[str]] = {}
    if not path.exists():
        return out
    ev = None
    for line in path.read_text(encoding="utf-8").splitlines():
        m = re.match(r"def on_(\S+) \(s : State\)", line)
        if m:
            ev = m.group(1)
            continue
        if line.startswith(("def ", "/--", "end ")) or not line.strip():
            ev = None
            continue
        if ev:
            a = re.match(r"\s+([A-Za-z_][A-Za-z0-9_']*) := (.*?),?\s*}?$", line)
            if a and not a.group(2).startswith("nx_"):
                out[(ev, a.group(1))] = set(FIELD.findall(a.group(2)))
    return out


def after_event(field: str, ev: str, nexts: dict, cone: dict, direct: dict) -> set[str]:
    """The fields that `field`'s value after `ev` depends on."""
    d = nexts.get(ev, {}).get(field)
    if d:
        return cone.get(d, {field})
    if (ev, field) in direct:
        return direct[(ev, field)]
    return {field}


def compile_module(root: Path, module: str, log: Path) -> bool:
    """Compile one module to its .olean, unless it is up to date."""
    if REUSE and up_to_date(root, module, log):
        return True
    src = module_path(root, module)
    out = Path(root) / ".lake" / "build" / "lib" / "lean" / Path(*module.split("."))
    out.parent.mkdir(parents=True, exist_ok=True)
    p = subprocess.run(["lake", "env", "lean", "-o", str(out.with_suffix(".olean")),
                        "-i", str(out.with_suffix(".ilean")), str(src)],
                       cwd=root, capture_output=True, text=True, encoding="utf-8", errors="replace")
    log.parent.mkdir(parents=True, exist_ok=True)
    log.write_text(p.stdout + p.stderr, encoding="utf-8")
    return p.returncode == 0


def compile_all(root: Path, modules: list[str], logdir: Path, jobs: int) -> dict[str, bool]:
    with ThreadPoolExecutor(max_workers=max(1, jobs)) as ex:
        res = list(ex.map(lambda m: compile_module(root, m, logdir / f"{m.split('.')[-1]}.log"), modules))
    return dict(zip(modules, res))


def error_lines(log: Path, file_name: str) -> list[int]:
    """Line numbers of errors reported in `file_name`."""
    pat = re.compile(rf"{re.escape(file_name)}:(\d+):\d+: error")
    return [int(m.group(1)) for m in pat.finditer(log.read_text(encoding="utf-8", errors="replace"))]


if __name__ == "__main__":  # axilicon.sh: summary of a log's axiom report, exit 1 if not acceptable
    ok, text = axioms(Path(sys.argv[1]))
    print(text)
    sys.exit(not ok)
