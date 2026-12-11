#!/usr/bin/env bash
# Full LibreLane flow (synthesis through routing and sign-off) on one chip, run tag silean_full.
#   scripts/librelane_full.sh CHIP        (config: chip_datasets/librelane/CHIP/config.json)
# Log: build/ll_full_CHIP.log. P for Proof 3 is runs/silean_full/final/nl/<top>.nl.v.
chip=$1
. /nix/var/nix/profiles/default/etc/profile.d/nix-daemon.sh
E=$(cd "$(dirname "$0")/.." && pwd)
B=$(cd "$E/.." && pwd)
cd "$B/librelane" || exit 1
start=$(date +%s)
nix-shell --run "librelane --run-tag silean_full --overwrite $B/chip_datasets/librelane/$chip/config.json" \
  > "$E/build/ll_full_$chip.log" 2>&1
rc=$?
echo "exit $rc after $(( $(date +%s) - start )) s"
tail -30 "$E/build/ll_full_$chip.log"
ls "$B/chip_datasets/librelane/$chip/runs/silean_full/final/nl" 2>/dev/null
