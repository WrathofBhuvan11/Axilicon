#!/usr/bin/env bash
# Gate netlist (e.g. LibreLane final/nl/<top>.nl.v) -> Lean gate model.
#   scripts/gates_from_netlist.sh NAME TOP NAMESPACE NETLIST.v
# Writes build/gates/NAME/{NAME_gates.json, Model.lean, manifest.json}. Yosys
# reads cell interfaces from every generated library's Liberty file.
set -uo pipefail
ENGINE=$(cd "$(dirname "$0")/.." && pwd)
LIBS=$(/usr/bin/python3 -I -c 'import json,sys,glob; print("; ".join("read_liberty -lib " + json.load(open(f))["liberty_path"] for f in sorted(glob.glob(sys.argv[1] + "/lce/lib_*.json"))))' "$ENGINE")
[ -n "$LIBS" ] || { echo "no standard-cell library tables (run scripts/gen_liberty.py)"; exit 1; }
name=$1; top=$2; ns=$3; nl=$(realpath "$4")
D=$ENGINE/build/gates/$name
mkdir -p "$D"
cp "$nl" "$D/${name}_gates.v"
cd "$D"
yosys -q -p "$LIBS; read_verilog ${name}_gates.v; hierarchy -top $top; write_json ${name}_gates.json" \
  2>/dev/null || { echo "reading the gate netlist failed"; exit 1; }
cd "$ENGINE"
/usr/bin/python3 run_lce.py "$D/${name}_gates.json" --top "$top" --namespace "$ns" \
  -o "$D/Model.lean" --manifest "$D/manifest.json" --stats
