"""Command line: python3 run_lce.py design.json -o ../chip_datasets/counter/rtl_lean/Rtl.lean [--top counter] [--manifest m.json]"""

from __future__ import annotations

import argparse
import json
import sys
from pathlib import Path

from . import __version__
from .emit import compile_netlist
from .errors import EngineError
from .netlist import load, summary


def main(argv: list[str] | None = None) -> int:
    sys.setrecursionlimit(100000)  # dependency walks over deep combinational cones
    ap = argparse.ArgumentParser(prog="lce", description="Lean Chip Engine: Yosys JSON netlist -> Lean DUT model")
    ap.add_argument("netlist", help="Yosys JSON file (from write_json, after proc; flatten)")
    ap.add_argument("-o", "--output", help="Lean file to write (default: print to stdout)")
    ap.add_argument("--top", help="module to compile, if the JSON holds several")
    ap.add_argument("--namespace", help="Lean namespace (default: Dut.<TopName>)")
    ap.add_argument("--manifest", help="also write a JSON map from netlist ports to Lean fields and events")
    ap.add_argument("--stats", action="store_true", help="print cell counts by type before compiling")
    ap.add_argument("--version", action="version", version=f"lce {__version__}")
    args = ap.parse_args(argv)

    man: dict = {}
    try:
        mod = load(args.netlist, args.top)
        if args.stats:
            print(summary(mod), flush=True)  # before any error text on stderr
        text = compile_netlist(mod, args.namespace, Path(args.netlist).name, man)
    except EngineError as e:
        print(e, file=sys.stderr)
        return 1

    if args.output:
        out = Path(args.output)
        out.parent.mkdir(parents=True, exist_ok=True)
        # Always LF, also under Windows Python, so regenerated files are byte-identical.
        with open(out, "w", encoding="utf-8", newline="\n") as f:
            f.write(text)
        print(f"wrote {out}")
    else:
        sys.stdout.write(text)
    if args.manifest:
        with open(args.manifest, "w", encoding="utf-8", newline="\n") as f:
            json.dump(man, f, indent=1)
            f.write("\n")
    return 0


if __name__ == "__main__":
    sys.exit(main())
