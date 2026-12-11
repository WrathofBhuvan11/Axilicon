#!/usr/bin/env bash
# Validation of generated standard-cell libraries against the PDK's Verilog cell models.
#   scripts/validate_library.sh [LIBRARY ...]     (default: every lce/lib_*.json)
# Per library: simulate, write theorems (validate_library.py), build Hw.<library>, kernel-check.
set -uo pipefail
ENGINE=$(cd "$(dirname "$0")/.." && pwd)
[ -f "$HOME/.elan/env" ] && . "$HOME/.elan/env"
cd "$ENGINE"
libs=("$@")
if [ ${#libs[@]} -eq 0 ]; then
  for f in lce/lib_*.json; do b=$(basename "$f" .json); libs+=("${b#lib_}"); done
fi
grand=0; grandbad=0
for L in "${libs[@]}"; do
  echo "=== $L"
  /usr/bin/python3 -I scripts/validate_library.py "$L" || { echo "$L: simulation step failed"; grandbad=$((grandbad + 1)); continue; }
  (cd lean && lake build "Hw.$L" >/dev/null) || { echo "lake build Hw.$L failed"; grandbad=$((grandbad + 1)); continue; }
  total=0; bad=0
  for f in build/validate_lib/$L/Check*.lean; do
    n=$(grep -c '^theorem' "$f")
    (cd lean && lake env lean "../$f") > "${f%.lean}.log" 2>&1
    errs=$(grep -c ': error' "${f%.lean}.log")
    total=$((total + n)); bad=$((bad + errs))
    printf '%-14s %5d theorems %4d failing\n' "$(basename "$f")" "$n" "$errs"
  done
  echo "$L: $total theorems, $bad failing"
  grand=$((grand + total)); grandbad=$((grandbad + bad))
done
echo "TOTAL: ${#libs[@]} libraries, $grand theorems, $grandbad failing"
