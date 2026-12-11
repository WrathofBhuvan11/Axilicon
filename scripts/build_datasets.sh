#!/usr/bin/env bash
# Build the Lean models of every chip in chip_datasets/:
#   RTL level  (Lean R) into lean_chip_engine/build/datasets/rtl/<chip>/
#   gate level (Lean G) into lean_chip_engine/build/datasets/gates/<chip>/
# A batch check that the engine accepts every chip (scratch output, not kept). The
# models the proofs use live in chip_datasets/<chip>/rtl_lean/, and the netlist each
# R comes from in chip_datasets/<chip>/netlist/.
#
#   scripts/build_datasets.sh                      # both levels, all chips
#   scripts/build_datasets.sh --rtl picorv32       # RTL level, one chip
#   scripts/build_datasets.sh --gates              # gate level, all chips
#   LEAN_CHECK=0 scripts/build_datasets.sh ...     # skip the Lean type-check (and lockstep)
#
# RTL level, per chip: Yosys (scripts/elaborate.sh) -> <chip>.json, then the
# Lean Chip Engine -> <Chip>.lean, a Lean type-check, and a lockstep run against
# a simulation of the same netlist.
# Gate level, per chip: LibreLane synthesis (chip_datasets/librelane/<chip>/config.json,
# `--to Yosys.Synthesis`) -> <top>.nl.v, then scripts/gates_from_netlist.sh (Yosys
# reads the netlist with the Liberty cell interfaces) -> <chip>_gates.json, then the
# same engine -> <Chip>Gates.lean (namespace Dut.<Chip>Gates) and manifest.json (the
# port and field map gen_proof2.py reads), and a Lean type-check.
# Everything each step prints goes to <chip>/build.log, and each level's STATUS.md
# gets one row per chip. A chip the engine refuses gets no .lean file: fail-closed.
#
# Python: $PYTHON if set; else conda's python.exe ($CONDA_PREFIX) if present;
# else python3. LibreLane: the clone in $LIBRELANE (default ../librelane), run
# through its nix-shell.
set -uo pipefail

ENGINE=$(cd "$(dirname "$0")/.." && pwd)
DATA=$(cd "$ENGINE/../chip_datasets" && pwd)
OUT=$ENGINE/build/datasets/rtl
GOUT=$ENGINE/build/datasets/gates
LIBRELANE=${LIBRELANE:-$(cd "$ENGINE/../librelane" 2>/dev/null && pwd)}
LEAN_CHECK=${LEAN_CHECK:-1}
DO_RTL=1; DO_GATES=1
case "${1:-}" in
  --rtl) DO_GATES=0; shift ;;
  --gates) DO_RTL=0; shift ;;
esac

# name | Yosys top module | Verilog files | CHPARAM overrides | prep function (optional)
# Files are relative to chip_datasets/, or to the folder a prep function sets in YOSYS_CWD.
CHIPS=(
  "afifo|afifo|wb2axip/rtl/afifo.v||"
  "axilxbar|axilxbar|wb2axip/rtl/axilxbar.v wb2axip/rtl/skidbuffer.v wb2axip/rtl/addrdecode.v||"
  "picorv32|picorv32|picorv32/picorv32.v||"
  # Tiny Tapeout 330: 2x2 int8 systolic-array TPU (sky130); file list from its info.yaml
  "tpu|tt_um_tpu|ECE298A-TPU/src/tpu.v ECE298A-TPU/src/systolic_array_2x2.v ECE298A-TPU/src/PE.v ECE298A-TPU/src/memory.v ECE298A-TPU/src/control_unit.v ECE298A-TPU/src/mmu_feeder.v ECE298A-TPU/src/delay_cell.v||"
)
# A prep function (5th field) can generate sources first and set YOSYS_CWD.
# No chip needs one at the moment.

# ---------------------------------------------------------------- python
if [ -n "${PYTHON:-}" ]; then
  PY=$PYTHON
elif [ -n "${CONDA_PREFIX:-}" ] && [ -x "$CONDA_PREFIX/python.exe" ]; then
  PY=$CONDA_PREFIX/python.exe
else
  PY=python3
fi
# Windows Python needs Windows paths; a new file's path is built from its folder.
topath() {
  if [[ $PY == *.exe ]]; then
    printf '%s\\%s' "$(wslpath -w "$(dirname "$1")")" "$(basename "$1")"
  else
    printf '%s' "$1"
  fi
}

# ---------------------------------------------------------------- build
# Lean, to type-check each generated model against lean/Hw (built first).
[ -f "$HOME/.elan/env" ] && . "$HOME/.elan/env"
LAKE=$(command -v lake || true)
[ "$LEAN_CHECK" = 0 ] && LAKE=""
if [ -n "$LAKE" ]; then
  (cd "$ENGINE/lean" && "$LAKE" build Hw >/dev/null 2>&1) || { echo "lake build Hw failed"; exit 1; }
fi

want=("$@")
mkdir -p "$OUT"
rows=()
echo "python: $PY"
echo "lake:   ${LAKE:-not used (LEAN_CHECK=0 or not found; models will not be type-checked)}"

for entry in "${CHIPS[@]}"; do
  [ "$DO_RTL" = 1 ] || break
  IFS='|' read -r name top files chparam prep <<< "$entry"
  if [ ${#want[@]} -gt 0 ] && [[ ! " ${want[*]} " == *" $name "* ]]; then continue; fi

  dir=$OUT/$name
  mkdir -p "$dir"
  rm -f "$dir"/*.lean
  log=$dir/build.log
  json=$dir/$name.json
  lean=$dir/${name^}.lean
  {
    echo "# $name  ($(date '+%Y-%m-%d %H:%M'))"
    echo "# files: $files"
    [ -n "$chparam" ] && echo "# CHPARAM: $chparam"
  } > "$log"

  YOSYS_CWD=$DATA
  if [ -n "${prep:-}" ]; then
    printf '%-10s prep ... ' "$name"
    if ! "$prep" "$dir" >> "$log" 2>&1; then
      echo "FAILED (see $log)"
      rows+=("| $name | prep ($prep) failed | - | - | - |")
      continue
    fi
    printf 'yosys ... '
  else
    printf '%-10s yosys ... ' "$name"
  fi
  # Run from chip_datasets/ (or the prep folder) with relative file names, so
  # source locations read "picorv32/picorv32.v:1245", not a machine-specific path.
  # shellcheck disable=SC2086  # $files is a space-separated list on purpose
  if ! (cd "$YOSYS_CWD" && CHPARAM="$chparam" "$ENGINE/scripts/elaborate.sh" "$top" "$json" $files) >> "$log" 2>&1; then
    echo "FAILED (see $log)"
    rows+=("| $name | Yosys failed | - | - | - |")
    continue
  fi

  printf 'engine ... '
  "$PY" "$(topath "$ENGINE/run_lce.py")" "$(topath "$json")" -o "$(topath "$lean")" --stats >> "$log" 2>&1
  rc=$?
  cells=$(grep -m1 -o 'cells: [0-9]*' "$log" | grep -o '[0-9]*' || echo "?")
  if [ $rc -eq 0 ]; then
    # A model only counts as built if Lean accepts it.
    if [ -n "$LAKE" ]; then
      printf 'lean ... '
      start=$(date +%s)
      if (cd "$ENGINE/lean" && "$LAKE" env lean "$lean") >> "$log" 2>&1; then
        secs=$(( $(date +%s) - start ))
        echo "# lean: type-checked in ${secs} s" >> "$log"
        # Lockstep: the model against a simulation of the same netlist (scripts/lockstep.py).
        printf 'lockstep ... '
        /usr/bin/python3 "$ENGINE/scripts/lockstep.py" "$json" --name "$name" \
          --steps "${LOCKSTEP_STEPS:-300}" >> "$log" 2>&1
        ls=$(/usr/bin/python3 -I -c "import json,sys; r=json.load(open(sys.argv[1])); print(r['status'], '(' + str(r.get('steps','?')) + ' steps, ' + ', '.join(r.get('events', [])) + '; ' + str(r.get('bits_compared',0)) + ' output bits agree, ' + str(r.get('bits_x_in_sim',0)) + ' x in simulation, ' + str(r.get('mismatches','?')) + ' mismatches)')" \
             "$ENGINE/build/lockstep/$name/result.json" 2>/dev/null || echo "ERROR (see build.log)")
        echo "# lockstep: $ls" >> "$log"
        echo "OK -> ${name^}.lean (type-checked, ${secs} s; lockstep ${ls%% *})"
        rows+=("| $name | **Lean DUT built, type-checked** (${secs} s) | **${ls%% *}** ${ls#* } | $cells | \`${name^}.lean\` |")
      else
        echo "LEAN REJECTED ${name^}.lean (see $log)"
        rows+=("| $name | generated, but **Lean rejected it** (see build.log) | - | $cells | \`${name^}.lean\` |")
      fi
    else
      echo "OK -> ${name^}.lean (not type-checked)"
      rows+=("| $name | Lean DUT generated, **not type-checked** (LEAN_CHECK=0 or lake not found) | - | $cells | \`${name^}.lean\` |")
    fi
  else
    n=$(grep -c '^  - ' "$log")
    echo "refused: $n problem(s) (see $log)"
    kinds=$(grep '^  - ' "$log" \
            | grep -oE '\$[a-z_0-9]+ is (not modelled yet|refused)|unknown cell type \$[a-z_0-9]+|multi-clock|falling-edge|tri-state|combinational loop' \
            | sort | uniq -c | awk '{c=$1; $1=""; printf "%s%s ×%s", sep, substr($0,2), c; sep="; "}')
    rows+=("| $name | refused ($n): $kinds | - | $cells | - |")
  fi
done

# ---------------------------------------------------------------- status
if [ ${#want[@]} -eq 0 ] && [ "$DO_RTL" = 1 ]; then
  {
    echo "# Lean DUT models: build status"
    echo
    echo "Generated by \`lean_chip_engine/scripts/build_datasets.sh\` on $(date '+%Y-%m-%d %H:%M')."
    echo "Do not edit files in this folder by hand; rerun the script."
    echo
    echo "| Chip | Result | Lockstep vs netlist simulation | Cells | Lean file |"
    echo "|---|---|---|---|---|"
    printf '%s\n' "${rows[@]}"
  } > "$OUT/STATUS.md"
  echo "wrote $OUT/STATUS.md"
fi

# ---------------------------------------------------------------- gate level (Lean G)
# LibreLane runs in its own nix-shell; the engine and Lean run here as for the RTL level.
librelane_synth() {  # config.json -> runs/silean_synth/final/nl/<top>.nl.v
  [ -n "$LIBRELANE" ] || { echo "LibreLane clone not found (set LIBRELANE)"; return 1; }
  # shellcheck disable=SC1091
  [ -f /nix/var/nix/profiles/default/etc/profile.d/nix-daemon.sh ] && . /nix/var/nix/profiles/default/etc/profile.d/nix-daemon.sh
  (cd "$LIBRELANE" && nix-shell --run "librelane --run-tag silean_synth --overwrite --to Yosys.Synthesis '$1'")
}

grows=()
for entry in "${CHIPS[@]}"; do
  [ "$DO_GATES" = 1 ] || break
  IFS='|' read -r name top files chparam prep <<< "$entry"
  if [ ${#want[@]} -gt 0 ] && [[ ! " ${want[*]} " == *" $name "* ]]; then continue; fi

  cfg=$DATA/librelane/$name/config.json
  gdir=$GOUT/$name
  mkdir -p "$gdir"
  rm -f "$gdir"/*.lean "$gdir"/*.nl.v "$gdir"/*.json
  log=$gdir/build.log
  glean=$gdir/${name^}Gates.lean
  ns=Dut.${name^}Gates
  { echo "# $name gates  ($(date '+%Y-%m-%d %H:%M'))"; echo "# LibreLane config: $cfg"; } > "$log"
  if [ ! -f "$cfg" ]; then
    echo "$name: no LibreLane config"
    grows+=("| $name | no LibreLane config (chip_datasets/librelane/$name/config.json) | - | - |")
    continue
  fi

  printf '%-10s librelane ... ' "$name"
  start=$(date +%s)
  if ! librelane_synth "$cfg" >> "$log" 2>&1; then
    echo "FAILED (see $log)"
    grows+=("| $name | LibreLane synthesis failed (see build.log) | - | - |")
    continue
  fi
  echo "# librelane: synthesis in $(( $(date +%s) - start )) s" >> "$log"
  nl=$DATA/librelane/$name/runs/silean_synth/final/nl/$top.nl.v
  if [ ! -f "$nl" ]; then
    echo "FAILED: no $nl"
    grows+=("| $name | LibreLane wrote no netlist | - | - |")
    continue
  fi
  cp "$nl" "$gdir/"
  stdcells=$(grep -oE '^\s*[a-z0-9_]+__[a-z0-9_]+ ' "$nl" | wc -l)

  printf 'engine ... '
  # build/gates/dataset_<chip>/ keeps the engine's working files apart from the Proof 2 ones.
  "$ENGINE/scripts/gates_from_netlist.sh" "dataset_$name" "$top" "$ns" "$nl" >> "$log" 2>&1
  rc=$?
  W=$ENGINE/build/gates/dataset_$name
  if [ $rc -ne 0 ] || [ ! -f "$W/Model.lean" ]; then
    n=$(grep -c '^  - ' "$log")
    echo "refused: $n problem(s) (see $log)"
    kinds=$(grep '^  - ' "$log" | sed -E 's/^  - //' | cut -c1-80 | sort | uniq -c | sort -rn | head -3 \
            | awk '{c=$1; $1=""; printf "%s%s ×%s", sep, substr($0,2), c; sep="; "}')
    grows+=("| $name | refused ($n): $kinds | $stdcells | - |")
    continue
  fi
  cp "$W/Model.lean" "$glean"
  cp "$W/manifest.json" "$gdir/manifest.json"
  cp "$W/dataset_${name}_gates.json" "$gdir/${name}_gates.json"

  if [ -n "$LAKE" ]; then
    printf 'lean ... '
    start=$(date +%s)
    if (cd "$ENGINE/lean" && "$LAKE" env lean "$glean") >> "$log" 2>&1; then
      secs=$(( $(date +%s) - start ))
      echo "# lean: type-checked in ${secs} s" >> "$log"
      echo "OK -> ${name^}Gates.lean (type-checked, ${secs} s)"
      grows+=("| $name | **Lean G built, type-checked** (${secs} s) | $stdcells | \`${name^}Gates.lean\` |")
    else
      echo "LEAN REJECTED (see $log)"
      grows+=("| $name | generated, but **Lean rejected it** (see build.log) | $stdcells | \`${name^}Gates.lean\` |")
    fi
  else
    echo "OK -> ${name^}Gates.lean (not type-checked)"
    grows+=("| $name | Lean G generated, **not type-checked** (LEAN_CHECK=0 or lake not found) | $stdcells | \`${name^}Gates.lean\` |")
  fi
done

if [ ${#want[@]} -eq 0 ] && [ "$DO_GATES" = 1 ]; then
  {
    echo "# Lean gate models (Lean G): build status"
    echo
    echo "Generated by \`lean_chip_engine/scripts/build_datasets.sh\` on $(date '+%Y-%m-%d %H:%M')."
    echo "Do not edit files in this folder by hand; rerun the script."
    echo "Netlists: LibreLane synthesis of \`chip_datasets/librelane/<chip>/config.json\`."
    echo
    echo "| Chip | Result | Standard cells | Lean file |"
    echo "|---|---|---|---|"
    printf '%s\n' "${grows[@]}"
  } > "$GOUT/STATUS.md"
  echo "wrote $GOUT/STATUS.md"
fi
