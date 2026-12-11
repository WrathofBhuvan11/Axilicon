"""Generate lce/cell_interface.json mechanically. Nothing in it is typed by hand.

    python3 scripts/gen_interface.py [/usr/share/yosys/simlib.v]

Sources, all read as data:
  * Yosys simlib.v       : each cell's parameters (order, default) and ports
                           (order, direction, width expression).
  * lean/Hw/Cells.lean   : which cells have a Lean definition, whether that
                           definition takes an `X_UNDEF` free value or an
                           equality proof `_h : P = Q`, which parameters are
                           `Bool`, which input ports are edge ports (`X_OLD X`),
                           and which outputs are passed in as current state.
  * CELLS.md             : each cell's status and note, for refusal messages.

The engine only reads the JSON, so it runs without access to simlib.v.
"""

from __future__ import annotations

import hashlib
import json
import re
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]


def parse_simlib(text: str) -> dict:
    cells = {}
    for m in re.finditer(r"^module \\(\$\w+)\s*\(([^)]*)\);(.*?)^endmodule", text, re.S | re.M):
        name, portlist, body = m.group(1), m.group(2), m.group(3)
        ports = [p.strip() for p in portlist.split(",") if p.strip()]
        # top-level parameters only: stop at the first generate/always/function/assign/initial block
        head = re.split(r"^\s*(generate|always|function|assign|initial|integer|genvar|wire|reg\b|localparam|`define|\\\$)",
                        body, maxsplit=1, flags=re.M)[0]
        params = [(p, d.strip()) for p, d in re.findall(r"^\s*parameter\s+(?:\[[^\]]*\]\s*)?(\w+)\s*=\s*([^;]+);", head, re.M)]
        dirs, widths = {}, {}
        for d, rng, names in re.findall(r"^\s*(input|output)\s+(?:reg\s+|wire\s+)?(\[[^\]]*\])?\s*([\w\s,]+?)\s*(?:=[^;]*)?;", body, re.M):
            for n in [x.strip() for x in names.split(",") if x.strip()]:
                dirs[n] = d
                if rng:
                    msb, lsb = rng[1:-1].split(":")
                    widths[n] = [msb.strip(), lsb.strip()]
                else:
                    widths[n] = ["0", "0"]
        cells[name] = {
            "params": [{"name": p, "default": d} for p, d in params],
            "ports": [{"name": p, "dir": dirs.get(p, "?"), "msb": widths.get(p, ["?", "?"])[0],
                       "lsb": widths.get(p, ["?", "?"])[1]} for p in ports],
        }
    return cells


def parse_lean(text: str) -> dict:
    """Signature facts for every `def` in namespace Hw.Cells that matches a cell."""
    out = {}
    for m in re.finditer(r"^def (\w+)\s*(.*?):=", text, re.S | re.M):
        name, sig = m.group(1), m.group(2)
        req = re.search(r"\(_h\s*:\s*(\w+)\s*=\s*(\w+)\)", sig)
        args, bools = [], set()
        for names, typ in re.findall(r"\(([\w\s]+?)\s*:\s*([^()]+?)\)", sig):
            args += names.split()
            if typ.strip() == "Bool":
                bools.update(names.split())
        out["$" + name] = {
            "lean": f"Hw.Cells.{name}",
            "x_undef": "X_UNDEF" in sig,
            "requires_equal": [req.group(1), req.group(2)] if req else None,
            "_args": args,
            "_bools": bools,
        }
    return out


def signature_roles(cell: dict, lean: dict) -> dict:
    """Read each argument's role off the Lean signature (names only, no semantics):
    Bool parameters; edge ports (passed as `X_OLD X`); outputs passed in as the
    current state (`Q` of a flip-flop)."""
    args, bools = lean.pop("_args"), lean.pop("_bools")
    ins = [p["name"] for p in cell["ports"] if p["dir"] == "input"]
    outs = [p["name"] for p in cell["ports"] if p["dir"] == "output"]
    return {
        "bool_params": [p["name"] for p in cell["params"] if p["name"] in bools],
        "edge_ports": [p for p in ins if f"{p}_OLD" in args],
        "state_ports": [p for p in outs if p in args],
    }


def parse_cells_md(text: str) -> dict:
    out = {}
    for line, cell, status, note in re.findall(r"^\|\s*(\d+)\s*\|\s*`(\$\w+)`\s*\|\s*([^|]+?)\s*\|\s*([^|]*?)\s*\|", text, re.M):
        out[cell] = {"status": status, "note": note}
    return out


def main() -> None:
    simlib_path = Path(sys.argv[1] if len(sys.argv) > 1 else "/usr/share/yosys/simlib.v")
    simlib_text = simlib_path.read_text(encoding="utf-8")
    cells = parse_simlib(simlib_text)
    lean = parse_lean((ROOT / "lean" / "Hw" / "Cells.lean").read_text(encoding="utf-8"))
    md = parse_cells_md((ROOT / "CELLS.md").read_text(encoding="utf-8"))
    for name, c in cells.items():
        if name in lean:
            c.update(signature_roles(c, lean[name]))
            c.update(lean[name])
        else:
            c.update({"lean": None, "x_undef": False, "requires_equal": None,
                      "bool_params": [], "edge_ports": [], "state_ports": []})
        c.update(md.get(name, {"status": "unclassified", "note": ""}))
    helpers = sorted(n[1:] for n in lean if n not in cells)  # Lean defs that are not cells
    print(f"Lean helpers (not cells): {helpers}")
    doc = {
        "generated_by": "scripts/gen_interface.py (do not edit)",
        "simlib": str(simlib_path),
        "simlib_sha256": hashlib.sha256(simlib_text.encode("utf-8")).hexdigest(),
        "cells": cells,
    }
    out = ROOT / "lce" / "cell_interface.json"
    with open(out, "w", encoding="utf-8", newline="\n") as f:
        json.dump(doc, f, indent=1, sort_keys=True)
        f.write("\n")
    n_lean = sum(1 for c in cells.values() if c["lean"])
    print(f"wrote {out}: {len(cells)} cells from simlib, {n_lean} with a Lean definition")

    # Tag every Hw.Cells definition (cells and helpers) for `simp only [hw_unfold]`,
    # so generated proofs unfold whichever cells a netlist uses without naming them.
    cells_lean = (ROOT / "lean" / "Hw" / "Cells.lean").read_text(encoding="utf-8")
    names = re.findall(r"^(?:@\[[^\]]*\]\s*)?(?:def|abbrev)\s+(\w+)", cells_lean, re.M)
    tag = ROOT / "lean" / "Hw" / "CellsUnfold.lean"
    with open(tag, "w", encoding="utf-8", newline="\n") as f:
        f.write("import Hw.Cells\nimport Hw.Unfold\n\n"
                "-- Generated by scripts/gen_interface.py (do not edit): every Hw.Cells definition\n"
                "-- in the `hw_unfold` simp set.\n")
        f.write("attribute [hw_unfold]\n" + "\n".join(f"  Hw.Cells.{n}" for n in names) + "\n")
    print(f"wrote {tag}: {len(names)} definitions tagged")


if __name__ == "__main__":
    main()
