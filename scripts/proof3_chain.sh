#!/usr/bin/env bash
# Proof 3 for one chip: G from LibreLane's synthesis netlist, P from its routed netlist, then the
# refinement P -> G, all from the full-flow run (scripts/librelane_full.sh CHIP).
#   scripts/proof3_chain.sh CHIP TOP CAMEL [CHUNKS]     e.g. scripts/proof3_chain.sh afifo afifo Afifo 8
# Writes ../chip_datasets/<CHIP>/rtl_lean/{Gates,Routed}.lean and ../chip_datasets/<CHIP>/lean_tb/Proof3{,/*}.lean.
# Then: cd ../chip_datasets && lake build <CHIP>.lean_tb.Proof3
set -u
chip=$1; top=$2; camel=$3; chunks=${4:-8}
E=$(cd "$(dirname "$0")/.." && pwd)
RUN=$E/../chip_datasets/librelane/$chip/runs/silean_full
cd "$E" || exit 1
W=build/proof3_$chip; mkdir -p "$W"
[ -f "$RUN/final/nl/$top.nl.v" ] || { echo "no routed netlist: $RUN/final/nl/$top.nl.v"; exit 1; }

echo "== G (synthesis netlist)"
scripts/gates_from_netlist.sh "${chip}_g" "$top" "Dut.${camel}Gates" "$RUN/06-yosys-synthesis/$top.nl.v" | tail -2 || exit 1
cp "build/gates/${chip}_g/Model.lean" "../chip_datasets/${chip}/rtl_lean/Gates.lean"
cp "build/gates/${chip}_g/manifest.json" "$W/${chip}_g.json"

echo "== P (routed netlist)"
scripts/gates_from_netlist.sh "${chip}_p" "$top" "Dut.${camel}Routed" "$RUN/final/nl/$top.nl.v" | tail -3 || exit 1
cp "build/gates/${chip}_p/Model.lean" "../chip_datasets/${chip}/rtl_lean/Routed.lean"
cp "build/gates/${chip}_p/manifest.json" "$W/${chip}_p.json"

echo "== Proof 3: P refines G"
/usr/bin/python3 scripts/gen_proof2.py "$W/${chip}_g.json" "$W/${chip}_p.json" \
  --rtl-module "${chip}.rtl_lean.Gates" --gates-module "${chip}.rtl_lean.Routed" --out-module "${chip}.lean_tb.Proof3" --chunks "$chunks"
grep -h "ρ pairs\|left out\|no gate partner" "../chip_datasets/${chip}/lean_tb/Proof3/Base.lean"
