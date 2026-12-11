"""Generate a Lean cell library and an engine cell table from a Liberty file.

    # from a LibreLane run (library, Liberty corners, cell models, exclusion lists):
    /usr/bin/python3 scripts/gen_liberty.py --librelane RUN/resolved.json
    # or with every path given:
    /usr/bin/python3 scripts/gen_liberty.py --lib LIB.lib --library NAME \\
        [--corners A.lib B.lib ...] [--models a.v b.v ...] [--no-synth FILE] [--no-pnr FILE]

Nothing about a particular PDK is built in. A LibreLane run's `resolved.json`
names the standard-cell library (`STD_CELL_LIBRARY`), one Liberty file per
timing corner (`LIB`), the corner synthesis maps against (`DEFAULT_CORNER`),
the PDK's Verilog cell models (`CELL_VERILOG_MODELS`), and the cells synthesis
and placement may not use (`SYNTH_EXCLUDED_CELL_FILE`, `PNR_EXCLUDED_CELL_FILE`,
`EXTRA_EXCLUDED_CELLS`). The generator reads those and writes, mechanically
and only from the Liberty text (nothing typed by hand):
  * lean/Hw/<library>.lean       one Lean definition per cell (namespace Hw.<library>)
  * lce/lib_<library>.json       the engine's table: ports, directions, event ports,
                                 state variable, output functions, status per cell,
                                 whether synthesis and placement may use the cell
  * libraries/<library>.md       every cell with its status
  * LIBRARIES.md                 one line per generated library (rebuilt each run)

Every other Liberty file of the library (the other corners) is parsed too. A
cell whose function, pins or storage group differ between two corners is
refused: the Lean definition would depend on the corner.

How a cell becomes Lean:
  * Logic cell: each output's `function` becomes an expression over `BitVec 1`
    (`!` -> `~~~`, `&` `*` -> `&&&`, `|` `+` -> `|||`, `^` -> `^^^`). Several
    outputs give a tuple in Liberty's pin order.
  * Flip-flop (`ff ("IQ","IQ_N")`): a storage cell in the engine's convention.
    Arguments: each input pin in Liberty order; pins of `clocked_on`, `clear` and
    `preset` are event pins, passed as `X_OLD X`; then the current `IQ`. Result:
    the next `IQ`, with Liberty's semantics: `clear` and `preset` act at once and
    as long as they hold (levels); both together give `clear_preset_var1`;
    otherwise a 0->1 change of `clocked_on` loads `next_state`. Output pins are
    separate functions of `IQ` (`<cell>_<pin>`).
  * Refused, with the reason: latches and `statetable` cells (level-sensitive
    storage, like the simlib latches), integrated clock gates (a latch on the
    clock), outputs with `three_state` (tri-state), and constructs this
    generator does not know. Cells with no output pins are dropped (fill, tap,
    decap, diode).
  * Pin names that are Lean keywords are written `«name»`.
"""

from __future__ import annotations

import argparse
import fnmatch
import hashlib
import json
import re
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]

# ------------------------------------------------------------------ Liberty parser

TOKEN = re.compile(r'\s+|/\*.*?\*/|//[^\n]*|\\\n|"(?:[^"\\]|\\.)*"|[(){}:;,]|[^\s(){}:;,"]+', re.S)


def tokens(text: str):
    for m in TOKEN.finditer(text):
        t = m.group(0)
        if t[0].isspace() or t.startswith("/*") or t.startswith("//") or t == "\\\n":
            continue
        yield t


class Group:
    def __init__(self, kind: str, args: list[str]) -> None:
        self.kind, self.args = kind, args
        self.attrs: dict[str, str] = {}
        self.groups: list[Group] = []

    def sub(self, kind: str) -> list["Group"]:
        return [g for g in self.groups if g.kind == kind]


def unq(s: str) -> str:
    return s[1:-1] if len(s) >= 2 and s[0] == s[-1] == '"' else s


def parse(text: str) -> Group:
    toks = list(tokens(text))
    pos = 0

    def group_body(g: Group) -> None:
        nonlocal pos
        while toks[pos] != "}":
            name = toks[pos]
            pos += 1
            if toks[pos] == ":":  # simple attribute
                pos += 1
                val = []
                while toks[pos] != ";":
                    val.append(toks[pos])
                    pos += 1
                pos += 1
                g.attrs[name] = unq(" ".join(val))
            elif toks[pos] == "(":
                pos += 1
                args = []
                while toks[pos] != ")":
                    if toks[pos] != ",":
                        args.append(unq(toks[pos]))
                    pos += 1
                pos += 1
                if toks[pos] == "{":
                    pos += 1
                    sub = Group(name, args)
                    group_body(sub)
                    g.groups.append(sub)
                else:  # complex attribute
                    if toks[pos] == ";":
                        pos += 1
                    g.attrs.setdefault(name, " ".join(args))
            else:
                raise SyntaxError(f"unexpected token {toks[pos]!r} after {name!r}")
        pos += 1

    assert toks[pos + 1] == "("
    name = toks[pos]
    pos += 2
    args = []
    while toks[pos] != ")":
        args.append(unq(toks[pos]))
        pos += 1
    pos += 2  # ) {
    root = Group(name, args)
    group_body(root)
    return root


# ------------------------------------------------------------------ Boolean functions

class FnError(ValueError):
    pass


def bool_expr(src: str, rename) -> str:
    """Liberty Boolean function -> Lean expression over `BitVec 1`.
    Precedence (Liberty): `!`/postfix `'` > `^` > `&` `*` juxtaposition > `|` `+`."""
    toks = re.findall(r"[A-Za-z_][A-Za-z0-9_\[\]\.]*|[01]|[!'^&*|+()]", src)
    if "".join(toks) != re.sub(r"\s+", "", src):
        raise FnError(f"cannot read function {src!r}")
    pos = 0

    def peek():
        return toks[pos] if pos < len(toks) else None

    def take():
        nonlocal pos
        pos += 1
        return toks[pos - 1]

    def p_or():
        x = p_and()
        while peek() in ("|", "+"):
            take()
            x = f"({x} ||| {p_and()})"
        return x

    def p_and():
        x = p_xor()
        while peek() in ("&", "*") or (peek() is not None and peek() not in ("|", "+", ")", "^")):
            if peek() in ("&", "*"):
                take()
            x = f"({x} &&& {p_xor()})"
        return x

    def p_xor():
        x = p_not()
        while peek() == "^":
            take()
            x = f"({x} ^^^ {p_not()})"
        return x

    def p_not():
        if peek() == "!":
            take()
            return f"(~~~{p_not()})"
        x = p_atom()
        while peek() == "'":
            take()
            x = f"(~~~{x})"
        return x

    def p_atom():
        t = take()
        if t == "(":
            x = p_or()
            if take() != ")":
                raise FnError(f"unbalanced parentheses in {src!r}")
            return x
        if t in ("0", "1"):
            return f"{t}#1"
        if t is None or not re.fullmatch(r"[A-Za-z_][A-Za-z0-9_]*", t):
            raise FnError(f"unexpected {t!r} in {src!r}")
        return rename(t)

    x = p_or()
    if pos != len(toks):
        raise FnError(f"trailing input in {src!r}")
    return x


def names_in(src: str) -> list[str]:
    return [t for t in re.findall(r"[A-Za-z_][A-Za-z0-9_]*", src)]


# ------------------------------------------------------------------ cells

LEAN_KEYWORDS = {
    "at", "by", "do", "else", "end", "fun", "have", "if", "in", "let", "match", "then", "with", "where", "from",
    "show", "open", "import", "namespace", "section", "variable", "universe", "def", "theorem", "lemma", "example",
    "abbrev", "instance", "structure", "class", "inductive", "axiom", "deriving", "mut", "for", "unless", "return",
    "try", "catch", "finally", "break", "continue", "calc", "suffices", "obtain", "nomatch", "local", "private",
    "protected", "partial", "noncomputable", "macro", "syntax", "notation", "set_option", "attribute", "opaque",
    "mutual", "Type", "Sort", "Prop", "forall", "exists"}


def lid(name: str) -> str:
    """A Liberty pin name as a Lean identifier: as is, or `«name»` when it is a Lean keyword."""
    return f"«{name}»" if name in LEAN_KEYWORDS else name


def lean_name(cell: str, prefix: str) -> str:
    n = cell[len(prefix):] if prefix and cell.startswith(prefix) else cell
    n = re.sub(r"[^A-Za-z0-9_]", "_", n)
    n = n if re.match(r"[A-Za-z_]", n) else "c_" + n
    return "c_" + n if n in LEAN_KEYWORDS else n


def signature(g: Group) -> str:
    """What decides a cell's Lean definition and status (pins, functions, storage
    groups; not timing). Two corners of one library must agree on it."""
    pins = [(p.args[0], p.attrs.get("direction"), p.attrs.get("function"), p.attrs.get("three_state"))
            for p in g.sub("pin")]
    st = [(k.kind, k.args, sorted(k.attrs.items())) for k in g.groups
          if k.kind in ("ff", "latch", "statetable", "ff_bank", "latch_bank", "bus", "bundle")]
    return json.dumps([pins, st, g.attrs.get("clock_gating_integrated_cell")], sort_keys=True)


def build_cell(g: Group, prefix: str, ns: str) -> tuple[dict, list[str]]:
    """(table entry, Lean lines) for one Liberty cell."""
    name = g.args[0]
    ln = lean_name(name, prefix)
    pins = [p for p in g.sub("pin")]
    ins = [p.args[0] for p in pins if p.attrs.get("direction") == "input"]
    outs = [p for p in pins if p.attrs.get("direction") == "output"]
    entry = {"params": [], "ports": [{"name": p.args[0], "dir": p.attrs.get("direction", "?"), "msb": "0", "lsb": "0"}
                                     for p in pins if p.attrs.get("direction") in ("input", "output")],
             "lean": None, "x_undef": False, "requires_equal": None, "bool_params": [],
             "edge_ports": [], "state_ports": [], "state_outputs": {}, "status": "", "note": ""}

    def refuse(status: str, note: str):
        entry.update(status=status, note=note)
        return entry, []

    if not outs:
        return refuse("Drop: no outputs", "no output pins (fill, tap, decap, diode)")
    if g.attrs.get("clock_gating_integrated_cell"):
        return refuse("Refuse: clock gating", f"integrated clock gate ({g.attrs['clock_gating_integrated_cell']}): a latch on the clock")
    if g.sub("latch") or g.sub("statetable"):
        return refuse("Refuse: latch", "level-sensitive storage (latch or statetable)")
    if any("three_state" in p.attrs for p in outs):
        return refuse("Refuse: tri-state", "output has three_state")
    if g.sub("ff_bank") or g.sub("latch_bank") or g.sub("bus") or g.sub("bundle"):
        return refuse("Refuse: unsupported", "bus, bundle or bank groups")
    ffs = g.sub("ff")
    if len(ffs) > 1:
        return refuse("Refuse: unsupported", "more than one ff group")
    doc = f"/-- `{name}`"
    try:
        if not ffs:
            exprs = []
            for p in outs:
                f = p.attrs.get("function")
                if f is None:
                    return refuse("Refuse: unsupported", f"output {p.args[0]} has no function")
                for v in names_in(f):
                    if v not in ins:
                        raise FnError(f"output {p.args[0]} reads {v}, which is not an input pin")
                exprs.append((p.args[0], f, bool_expr(f, lid)))
            doc += ": " + "; ".join(f"{o} = {f}" for o, f, _ in exprs) + " -/"
            binders = f"({' '.join(lid(v) for v in ins)} : BitVec 1) " if ins else ""
            if len(exprs) == 1:
                ret, body = "BitVec 1", exprs[0][2]
            else:
                ret = " × ".join(["BitVec 1"] * len(exprs))
                body = "(" + ", ".join(e for _, _, e in exprs) + ")"
            entry.update(lean=f"Hw.{ns}.{ln}", status="Lean", note="logic",
                         functions={o: f for o, f, _ in exprs})
            return entry, [doc, f"@[hw_unfold] def {ln} {binders}: {ret} :=", f"  {body}", ""]

        # flip-flop
        ff = ffs[0]
        iq, iqn = ff.args[0], ff.args[1] if len(ff.args) > 1 else None
        known = {"clocked_on", "next_state", "clear", "preset", "clear_preset_var1", "clear_preset_var2", "power_down_function"}
        extra = set(ff.attrs) - known
        if extra:
            return refuse("Refuse: unsupported", f"ff attributes {sorted(extra)}")
        clk, nxt = ff.attrs.get("clocked_on"), ff.attrs.get("next_state")
        if clk is None or nxt is None:
            return refuse("Refuse: unsupported", "ff without clocked_on or next_state")
        clr, pre = ff.attrs.get("clear"), ff.attrs.get("preset")
        both = {"H": "1#1", "L": "0#1"}.get(ff.attrs.get("clear_preset_var1", ""), None)
        if clr and pre and both is None:
            return refuse("Refuse: unsupported", f"clear_preset_var1 = {ff.attrs.get('clear_preset_var1')!r}")
        event_pins = []
        for e in [clk] + [x for x in (clr, pre) if x]:
            for v in names_in(e):
                if v not in ins:
                    raise FnError(f"ff reads {v}, which is not an input pin")
                if v not in event_pins:
                    event_pins.append(v)
        for v in names_in(nxt):
            if v not in ins and v not in (iq, iqn):
                raise FnError(f"next_state reads {v}, which is neither an input pin nor the state")
        liq = lid(iq)
        st = lambda v: liq if v == iq else (f"(~~~{liq})" if v == iqn else lid(v))  # noqa: E731
        old = lambda v: f"{v}_OLD"  # noqa: E731
        binders = []
        for p in ins:
            binders.append(f"({p}_OLD {lid(p)} : BitVec 1)" if p in event_pins else f"({lid(p)} : BitVec 1)")
        lines = []
        desc = f"ff {iq}: clocked_on {clk}; next_state {nxt}" + (f"; clear {clr}" if clr else "") + \
               (f"; preset {pre}" if pre else "") + (f"; both: {ff.attrs.get('clear_preset_var1')}" if clr and pre else "")
        lines.append(f"{doc}: {desc}. The next `{iq}` after an event. -/")
        lines.append(f"@[hw_unfold] def {ln} {' '.join(binders)} ({liq} : BitVec 1) : BitVec 1 :=")
        lines.append(f"  let rise : Bool := ({bool_expr(clk, old)}) == 0#1 && ({bool_expr(clk, lid)}) == 1#1")
        lines.append(f"  let clr : Bool := {'(' + bool_expr(clr, lid) + ') == 1#1' if clr else 'false'}")
        lines.append(f"  let pre : Bool := {'(' + bool_expr(pre, lid) + ') == 1#1' if pre else 'false'}")
        lines.append(f"  if clr && pre then {both or '0#1'} else if clr then 0#1 else if pre then 1#1")
        lines.append(f"  else if rise then {bool_expr(nxt, st)} else {liq}")
        lines.append("")
        state_outputs = {}
        for p in outs:
            f = p.attrs.get("function")
            if f is None:
                return refuse("Refuse: unsupported", f"output {p.args[0]} has no function")
            on = f"{ln}_{p.args[0]}"
            ren = lambda v: liq if v == iq else (f"(~~~{liq})" if v == iqn else (_ for _ in ()).throw(  # noqa: E731
                FnError(f"output {p.args[0]} reads {v}")))
            lines.append(f"/-- `{name}` output `{p.args[0]}` = {f}. -/")
            lines.append(f"@[hw_unfold] def {on} ({liq} : BitVec 1) : BitVec 1 := {bool_expr(f, ren)}")
            lines.append("")
            state_outputs[p.args[0]] = f"Hw.{ns}.{on}"
            entry.setdefault("state_output_src", {})[p.args[0]] = f
        entry.update(lean=f"Hw.{ns}.{ln}", status="Lean", note="flip-flop", edge_ports=event_pins,
                     state_ports=[iq], state_outputs=state_outputs, state_iq=[iq, iqn])
        return entry, lines
    except FnError as e:
        return refuse("Refuse: unsupported", str(e))


def from_librelane(path: str) -> dict:
    """The standard-cell library setup of a LibreLane run, from its `resolved.json`."""
    d = json.loads(Path(path).read_text(encoding="utf-8"))
    lib = d["STD_CELL_LIBRARY"]
    corners = d["LIB"]  # {corner pattern: [Liberty files]}
    default = d["DEFAULT_CORNER"]
    mine = lambda fs: [f for f in fs if Path(f).name.startswith(lib)]  # noqa: E731  (not EXTRA_LIBS macros)
    synth = sorted({f for pat, fs in corners.items() if fnmatch.fnmatchcase(default, pat) for f in mine(fs)})
    if len(synth) != 1:
        raise SystemExit(f"{path}: DEFAULT_CORNER {default!r} selects {len(synth)} Liberty files of {lib}: {synth}")
    every = sorted({f for fs in corners.values() for f in mine(fs)})
    return {"library": lib, "lib": synth[0], "corners": every, "models": d.get("CELL_VERILOG_MODELS") or [],
            "no_synth": d.get("SYNTH_EXCLUDED_CELL_FILE"), "no_pnr": d.get("PNR_EXCLUDED_CELL_FILE"),
            "extra_excluded": d.get("EXTRA_EXCLUDED_CELLS") or [], "source": str(Path(path).resolve()),
            "pdk": d.get("PDK"), "default_corner": default}


def patterns(path: str | None) -> list[str]:
    if not path:
        return []
    return [ln.split("#")[0].strip() for ln in Path(path).read_text(encoding="utf-8").splitlines()
            if ln.split("#")[0].strip()]


def common_prefix(names: list[str], library: str) -> str:
    """The cell-name prefix left out of the Lean names: `<library>__` when every cell
    has it, else the longest common prefix ending in `_`, else nothing."""
    if names and all(n.startswith(library + "__") for n in names):
        return library + "__"
    pre = names[0] if names else ""
    for n in names[1:]:
        while not n.startswith(pre):
            pre = pre[:-1]
    return pre[:pre.rfind("_") + 1] if "_" in pre else ""


def write_index() -> Path:
    """LIBRARIES.md: one line per generated library table."""
    rows = ["# Standard-cell libraries", "",
            "Generated by `scripts/gen_liberty.py` from every `lce/lib_*.json`. Do not edit.",
            "\"Synthesis\" counts the cells a LibreLane synthesis run may use (cells not in",
            "its exclusion lists); refused cells among them can only appear when the RTL has",
            "a latch or a tri-state, which Lean R refuses as well.", "",
            "| Library | Lean module | Cells | Lean | Refused | Dropped | Synthesis: Lean / refused / dropped |",
            "|---|---|---|---|---|---|---|"]
    for f in sorted((ROOT / "lce").glob("lib_*.json")):
        t = json.loads(f.read_text(encoding="utf-8"))
        cs = t["cells"].values()
        kind = lambda e: e["status"].split(":")[0]  # noqa: E731
        n = lambda it, k: sum(1 for e in it if kind(e) == k)  # noqa: E731
        syn = [e for e in cs if e.get("synth", True)]
        rows.append(f"| [`{t['library']}`](libraries/{t['library']}.md) | `{t.get('module', '?')}` | {len(cs)} | "
                    f"{n(cs, 'Lean')} | {n(cs, 'Refuse')} | {n(cs, 'Drop')} | "
                    f"{n(syn, 'Lean')} / {n(syn, 'Refuse')} / {n(syn, 'Drop')} |")
    out = ROOT / "LIBRARIES.md"
    out.write_text("\n".join(rows + [""]), encoding="utf-8", newline="\n")
    return out


def main() -> None:
    ap = argparse.ArgumentParser()
    ap.add_argument("--librelane", help="a LibreLane run's resolved.json")
    ap.add_argument("--lib", help="the Liberty file synthesis maps against")
    ap.add_argument("--library", help="library name (LibreLane's STD_CELL_LIBRARY)")
    ap.add_argument("--corners", nargs="*", default=[], help="every Liberty file of the library")
    ap.add_argument("--models", nargs="*", default=[], help="the PDK's Verilog cell models")
    ap.add_argument("--no-synth", help="cells synthesis may not use (one name or pattern per line)")
    ap.add_argument("--no-pnr", help="cells placement may not use")
    ap.add_argument("--skip-corners", action="store_true", help="do not compare the other corners")
    args = ap.parse_args()
    if args.librelane:
        cfg = from_librelane(args.librelane)
    elif args.lib and args.library:
        cfg = {"library": args.library, "lib": str(Path(args.lib).resolve()),
               "corners": sorted({str(Path(c).resolve()) for c in args.corners} | {str(Path(args.lib).resolve())}),
               "models": [str(Path(m).resolve()) for m in args.models], "no_synth": args.no_synth,
               "no_pnr": args.no_pnr, "extra_excluded": [], "source": "command line"}
    else:
        ap.error("give --librelane RESOLVED.json, or --lib and --library")
    library = cfg["library"]
    if not re.fullmatch(r"[A-Za-z_][A-Za-z0-9_]*", library):
        raise SystemExit(f"library name {library!r} is not a Lean identifier")
    ns, module = library, f"Hw.{library}"

    text = Path(cfg["lib"]).read_text(encoding="utf-8", errors="replace")
    lib = parse(text)
    groups = lib.sub("cell")
    prefix = common_prefix([g.args[0] for g in groups], library)

    # The other corners must give every cell the same pins, functions and storage.
    sig = {g.args[0]: signature(g) for g in groups}
    corner_report, differs = {}, {}
    for c in ([] if args.skip_corners else cfg["corners"]):
        if Path(c).resolve() == Path(cfg["lib"]).resolve():
            continue
        other = {g.args[0]: signature(g)
                 for g in parse(Path(c).read_text(encoding="utf-8", errors="replace")).sub("cell")}
        differ = sorted(n for n in sig if n in other and other[n] != sig[n])
        corner_report[Path(c).name] = {"cells": len(other), "missing": len(set(sig) - set(other)),
                                       "differ": differ}
        for n in differ:
            differs.setdefault(n, Path(c).name)
        print(f"  corner {Path(c).name}: {len(other)} cells, {len(differ)} differ")

    cells, lean = {}, []
    for g in groups:
        n = g.args[0]
        entry, lines = build_cell(g, prefix, ns)
        if n in differs and entry["status"] == "Lean":
            entry.update(status="Refuse: corners differ", note=f"pins or function differ in {differs[n]}",
                         lean=None, edge_ports=[], state_ports=[], state_outputs={})
            lines = []
        if entry["status"] == "Lean":
            entry["module"] = module
        cells[n] = entry
        lean += lines

    excl_s = patterns(cfg["no_synth"]) + list(cfg["extra_excluded"])
    excl_p = patterns(cfg["no_pnr"])
    for n, e in cells.items():
        e["synth"] = not any(fnmatch.fnmatchcase(n, p) for p in excl_s)
        e["pnr"] = not any(fnmatch.fnmatchcase(n, p) for p in excl_p)

    sha = hashlib.sha256(text.encode("utf-8", errors="replace")).hexdigest()
    head = [
        "import Hw.Unfold",
        "",
        "/-!",
        f"# `{module}`: the `{library}` standard cells, from Liberty",
        "",
        "Generated by `scripts/gen_liberty.py` from",
        f"`{Path(cfg['lib']).name}` (Liberty library `{lib.args[0]}`, SHA-256 `{sha[:16]}…`).",
        "Do not edit; regenerate. Each definition is a direct translation of the cell's",
        "Liberty `function` (logic cells) or `ff` group (flip-flops); see the script's",
        f"docstring for the rules. Refused and dropped cells are listed in `libraries/{library}.md`.",
        "-/",
        "",
        "set_option linter.unusedVariables false",
        "",
        f"namespace {module}",
        "",
    ]
    out_lean = ROOT / "lean" / "Hw" / f"{library}.lean"
    out_lean.write_text("\n".join(head + lean + [f"end {module}", ""]), encoding="utf-8", newline="\n")
    table = {"generated_by": "scripts/gen_liberty.py (do not edit)", "library": library, "module": module,
             "liberty": Path(cfg["lib"]).name, "liberty_path": cfg["lib"], "liberty_library": lib.args[0],
             "liberty_sha256": sha, "corners": corner_report, "models": cfg["models"],
             "no_synth": cfg["no_synth"], "no_pnr": cfg["no_pnr"], "source": cfg["source"],
             "prefix": prefix, "cells": cells}
    out_json = ROOT / "lce" / f"lib_{library}.json"
    with open(out_json, "w", encoding="utf-8", newline="\n") as f:
        json.dump(table, f, indent=1, sort_keys=True)
        f.write("\n")

    counts: dict[str, int] = {}
    scounts: dict[str, int] = {}
    for e in cells.values():
        counts[e["status"]] = counts.get(e["status"], 0) + 1
        if e["synth"]:
            scounts[e["status"]] = scounts.get(e["status"], 0) + 1
    fmt = lambda d: ", ".join(f"{k} {v}" for k, v in sorted(d.items()))  # noqa: E731
    md = [f"# `{library}`: cell coverage", "",
          f"Generated by `scripts/gen_liberty.py` from `{Path(cfg['lib']).name}` (SHA-256 `{sha[:16]}…`), "
          f"Lean module `{module}`. Do not edit.", "",
          f"Corners compared: {len(corner_report)}; cells whose function differs between corners: "
          f"{sum(len(r['differ']) for r in corner_report.values())}.",
          f"Synthesis exclusions: `{Path(cfg['no_synth']).name if cfg['no_synth'] else 'none'}`; "
          f"placement exclusions: `{Path(cfg['no_pnr']).name if cfg['no_pnr'] else 'none'}`.", "",
          f"**All cells ({len(cells)}):** {fmt(counts)}", "",
          f"**Cells synthesis may use ({sum(scounts.values())}):** {fmt(scounts)}", "",
          "| Cell | Status | Synthesis may use | Placement may use | Note |", "|---|---|---|---|---|"]
    md += [f"| `{c}` | {e['status']} | {'yes' if e['synth'] else 'no'} | {'yes' if e['pnr'] else 'no'} | {e['note']} |"
           for c, e in sorted(cells.items())]
    out_md = ROOT / "libraries" / f"{library}.md"
    out_md.parent.mkdir(exist_ok=True)
    out_md.write_text("\n".join(md + [""]), encoding="utf-8", newline="\n")
    idx = write_index()
    print(f"{library}: {len(cells)} cells: {fmt(counts)}")
    print(f"  synthesis may use {sum(scounts.values())}: {fmt(scounts)}")
    print(f"wrote {out_lean}, {out_json}, {out_md}, {idx}")


if __name__ == "__main__":
    main()
