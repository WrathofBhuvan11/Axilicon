#!/usr/bin/env bash
# Validation of the flip-flop and latch definitions in lean/Hw/Cells.lean against simlib.v.
#   scripts/validate_storage.sh [--configs N] [--steps N] [cell ...]
# Writes build/validate_storage/<cell>/{tb.v,iverilog.log,Check.lean,lean.log} and a summary.
set -uo pipefail
ENGINE=$(cd "$(dirname "$0")/.." && pwd)
[ -f "$HOME/.elan/env" ] && . "$HOME/.elan/env"
cd "$ENGINE"
/usr/bin/python3 -I scripts/validate_storage.py "$@" || exit 1
(cd lean && lake build Hw >/dev/null) || { echo "lake build Hw failed"; exit 1; }
echo
echo "=== Lean kernel check of every event"
total=0; bad=0
cells=$(/usr/bin/python3 -I -c "import json; print(' '.join(r['cell'].lstrip('\$') for r in json.load(open('build/validate_storage/report.json'))))")
for c in $cells; do
  f="build/validate_storage/$c/Check.lean"
  n=$(grep -c '^theorem' "$f")
  (cd lean && lake env lean "../$f") > "build/validate_storage/$c/lean.log" 2>&1
  errs=$(grep -c ': error' "build/validate_storage/$c/lean.log")
  total=$((total + n)); bad=$((bad + errs))
  printf '%-10s %5d events  %4d failing\n' "$c" "$n" "$errs"
done
echo "TOTAL: $total events, $bad failing"
