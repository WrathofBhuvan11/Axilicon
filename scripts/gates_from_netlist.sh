#!/usr/bin/env bash
# A gate netlist made elsewhere (LibreLane: runs/<tag>/final/nl/<top>.nl.v) -> Lean gate model.
#   scripts/gates_from_netlist.sh NAME TOP NAMESPACE NETLIST.v
# Writes build/gates/NAME/{NAME_gates.json, Model.lean, manifest.json}; the netlist is not changed.
# Yosys reads the cell interfaces from the Liberty file of every generated library
# (lce/lib_*.json, "liberty_path"), so the netlist may use any of them.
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
