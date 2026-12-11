#!/usr/bin/env bash
# Elaborate Verilog into the word-level Yosys JSON netlist the engine reads.
#
#   scripts/elaborate.sh <top> <out.json> <file.v> [<file.v> ...]
#
# Optional parameter overrides, as name/value pairs:
#   CHPARAM="WRITE_ON_POSEDGE 1 LGFIFO 3" scripts/elaborate.sh afifo afifo.json afifo.v
#
# The script is the one from Section 3.3 of the plan:
#   proc; flatten; opt_clean; memory -nomap; write_json
# FORMAL is deliberately NOT defined, so `ifdef FORMAL` checks inside the RTL
# are left out of the DUT model.
set -euo pipefail

if [ $# -lt 3 ]; then
  echo "usage: $0 <top> <out.json> <file.v> [<file.v> ...]" >&2
  exit 2
fi
command -v yosys >/dev/null || { echo "yosys not found; install it with: sudo apt install yosys" >&2; exit 1; }

top=$1; out=$2; shift 2

chparam=""
if [ -n "${CHPARAM:-}" ]; then
  read -r -a kv <<< "$CHPARAM"
  if [ $(( ${#kv[@]} % 2 )) -ne 0 ]; then echo "CHPARAM needs name/value pairs" >&2; exit 2; fi
  for ((k = 0; k < ${#kv[@]}; k += 2)); do chparam+=" -chparam ${kv[k]} ${kv[k+1]}"; done
fi

files=""
for f in "$@"; do files+=" \"$f\""; done

yosys -q -p "read_verilog -sv $files; hierarchy -check -top $top$chparam; proc; flatten; opt_clean; memory -nomap; write_json \"$out\""
echo "wrote $out"
