#!/usr/bin/env bash
# Validation of the four-valued cells (lean/Hw/BV4.lean) against simlib.v, plus bridge theorems.
#   scripts/validate_cells4.sh [--lib BV4.lean] [--configs N] [--vectors N] [cell ...]
set -uo pipefail
ENGINE=$(cd "$(dirname "$0")/.." && pwd)
[ -f "$HOME/.elan/env" ] && . "$HOME/.elan/env"
cd "$ENGINE"
/usr/bin/python3 -I scripts/validate_cells4.py "$@" || exit 1
(cd lean && lake build Hw.Cells >/dev/null) || { echo "lake build Hw.Cells failed"; exit 1; }
echo
echo "=== Lean kernel check (simlib cases by decide, bridges by bv_decide)"
cells=$(/usr/bin/python3 -I -c "import json; print(' '.join(r['cell'].lstrip('\$') for r in json.load(open('build/validate4/report.json'))))")
total=0; bridges=0; bad=0
for c in $cells; do
  f="build/validate4/$c/Check.lean"
  n=$(grep -c '^theorem c' "$f"); b=$(grep -c '^theorem bridge' "$f")
  (cd lean && lake env lean "../$f") > "build/validate4/$c/lean.log" 2>&1
  errs=$(grep -c ': error' "build/validate4/$c/lean.log")
  total=$((total + n)); bridges=$((bridges + b)); bad=$((bad + errs))
  printf '%-12s %4d cases %3d bridges  %3d failing\n' "$c" "$n" "$b" "$errs"
done
echo "TOTAL: $total cases, $bridges bridge theorems, $bad failing"
