#!/usr/bin/env bash
# Differential validation of lean/Hw/Cells.lean against Yosys's evaluator.
#   scripts/validate_cells.sh [--configs N] [--vectors N] [cell ...]
# Writes build/validate/<cell>/{cells.il,eval.ys,yosys.log,Check.lean} and a summary.
set -uo pipefail
ENGINE=$(cd "$(dirname "$0")/.." && pwd)
[ -f "$HOME/.elan/env" ] && . "$HOME/.elan/env"
cd "$ENGINE"
/usr/bin/python3 -I scripts/validate_cells.py "$@" || exit 1
(cd lean && lake build Hw >/dev/null) || { echo "lake build Hw failed"; exit 1; }
echo
echo "=== Lean kernel check of every case"
total=0; bad=0
for f in build/validate/*/Check.lean; do
  c=$(basename "$(dirname "$f")")
  n=$(grep -c '^theorem' "$f")
  start=$(date +%s)
  (cd lean && lake env lean "../$f") > "build/validate/$c/lean.log" 2>&1
  errs=$(grep -c ': error' "build/validate/$c/lean.log")
  total=$((total + n)); bad=$((bad + errs))
  printf '%-12s %5d cases  %4d failing  (%d s)\n' "$c" "$n" "$errs" $(( $(date +%s) - start ))
done
echo "TOTAL: $total cases, $bad failing"
