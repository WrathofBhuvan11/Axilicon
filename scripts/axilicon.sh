#!/usr/bin/env bash
# axilicon.sh: build a chip's Lean models and check its proofs, one command.
#
#   scripts/axilicon.sh CHIP --levels R,G,P            build the models you ask for
#   scripts/axilicon.sh CHIP --proofs 1,2,3            generate and check the proofs you ask for
#   scripts/axilicon.sh CHIP --levels R,G --proofs 2   e.g. only R and G, then Proof 2
#
# Models:  R  RTL model        (Yosys elaboration, then the engine)        rtl_lean/Rtl.lean
#          G  gate model       (LibreLane synthesis netlist)               rtl_lean/Gates.lean
#          P  routed model     (LibreLane routed netlist)                  rtl_lean/Routed.lean
# Proofs:  1  R meets the spec (written by you: lean_tb/Proof1.lean; checked, never generated)
#          2  G refines R      (generated and checked by check_proofs.py)
#          3  P refines G      (same, G as the upper model)
#
# Options:
#   --root DIR    the chips' Lean package (default: ../chip_datasets next to this engine)
#   --jobs N      proof files checked at once (default 1; a large cut file can need 7 GB)
#   --chunks N    files each generated proof is split into (default 8; more files, less memory each)
#   --fresh       rerun LibreLane even if its netlists exist, and recheck cached proofs
#   --inv         find invariants of both models first and let the cuts assume them
#
# Each chip folder <root>/CHIP/ holds axilicon.env (TOP, NAME, SOURCES, LIBRELANE_CONFIG,
# optional CHPARAM). ρ for Proofs 2 and 3 comes from names and value traces; no hints are
# needed. A model is replaced only when the new one differs, and the driver then says which
# proofs depend on it. A proof whose inputs are unchanged is not checked again. The run ends
# with a summary; logs go to build/axilicon/CHIP/ and build/check/CHIP/.
set -uo pipefail

ENGINE=$(cd "$(dirname "$0")/.." && pwd)
ROOT=$(cd "$ENGINE/.." && pwd)/chip_datasets
LIBRELANE=${LIBRELANE:-$(cd "$ENGINE/.." && pwd)/librelane}
LEVELS=""; PROOFS=""; JOBS=1; CHUNKS=8; FRESH=0; INV=""; CHIP=""

usage() { sed -n '2,25p' "$0" | sed 's/^# \{0,1\}//'; exit "${1:-0}"; }
while [ $# -gt 0 ]; do
  case "$1" in
    --levels) LEVELS=$2; shift 2 ;;
    --proofs) PROOFS=$2; shift 2 ;;
    --root)   ROOT=$(cd "$2" && pwd); shift 2 ;;
    --jobs)   JOBS=$2; shift 2 ;;
    --chunks) CHUNKS=$2; shift 2 ;;
    --fresh)  FRESH=1; shift ;;
    --inv)    INV=--inv; shift ;;
    -h|--help) usage 0 ;;
    -*) echo "unknown option $1"; usage 2 ;;
    *)  CHIP=$1; shift ;;
  esac
done
[ -n "$CHIP" ] || usage 2
[ -n "$LEVELS$PROOFS" ] || { echo "nothing to do: give --levels and/or --proofs"; exit 2; }
want() { [[ ",$1," == *",$2,"* ]]; }

C=$ROOT/$CHIP
[ -f "$C/axilicon.env" ] || { echo "no $C/axilicon.env"; exit 2; }
CHPARAM=""
# shellcheck disable=SC1091
. "$C/axilicon.env"
for v in TOP NAME SOURCES; do [ -n "${!v:-}" ] || { echo "axilicon.env: $v is not set"; exit 2; }; done
grep -q "name = \"$CHIP\"" "$ROOT/lakefile.toml" || { echo "add a [[lean_lib]] named $CHIP to $ROOT/lakefile.toml"; exit 2; }

LOG=$ENGINE/build/axilicon/$CHIP
mkdir -p "$LOG" "$C/netlist" "$C/rtl_lean" "$C/lean_tb"
[ -f "$HOME/.elan/env" ] && . "$HOME/.elan/env"
PY=/usr/bin/python3; [ -x "$PY" ] || PY=python3

ROWS=()
row() { ROWS+=("$(printf '%-26s %-6s %s' "$1" "$2" "$3")"); }
fail() { row "$1" FAIL "$2"; summary; exit 1; }
summary() {
  echo; echo "== axilicon $CHIP"
  for r in "${ROWS[@]}"; do echo "  $r"; done
  echo "  logs: $LOG"
}
secs() { echo "$(( $(date +%s) - $1 ))s"; }

# Install NEW as DEST only if the model differs; report what depends on it. Comment lines
# (source locations, the netlist's file name) do not count, so a rebuild that changes no
# logic leaves DEST and every proof built on it untouched.
logic() { grep -vE '^\s*--|^  Netlist:' "$1"; }
install_model() {  # new dest what dependents
  if [ -f "$2" ] && cmp -s <(logic "$1") <(logic "$2"); then
    rm -f "$1"; echo "unchanged"
  else
    mv "$1" "$2"; echo "CHANGED (recheck $4)"
  fi
}

# ---------------------------------------------------------------- LibreLane
librelane_run() {  # tag, extra args -> runs/<tag>
  local cfg=$ROOT/$LIBRELANE_CONFIG tag=$1; shift
  [ -f "$cfg" ] || { echo "no LibreLane config $cfg"; return 1; }
  [ -d "$LIBRELANE" ] || { echo "LibreLane clone not found (set LIBRELANE)"; return 1; }
  [ -f /nix/var/nix/profiles/default/etc/profile.d/nix-daemon.sh ] && \
    . /nix/var/nix/profiles/default/etc/profile.d/nix-daemon.sh
  (cd "$LIBRELANE" && nix-shell --run "librelane --run-tag $tag --overwrite $* '$cfg'")
}
RUNS=$(dirname "$ROOT/${LIBRELANE_CONFIG:-x}")/runs
# P needs G and P from one run (the full flow); G alone needs only synthesis.
if want "$LEVELS" P || want "$PROOFS" 3; then TAG=silean_full; else TAG=silean_synth; fi
SYN_NL=$RUNS/$TAG/06-yosys-synthesis/$TOP.nl.v
PNR_NL=$RUNS/silean_full/final/nl/$TOP.nl.v

# ---------------------------------------------------------------- R
if want "$LEVELS" R; then
  t=$(date +%s)
  (cd "$ROOT" && CHPARAM="$CHPARAM" "$ENGINE/scripts/elaborate.sh" "$TOP" "$C/netlist/$CHIP.json" $SOURCES) \
    > "$LOG/R.log" 2>&1 || fail "R: Yosys elaboration" "see $LOG/R.log"
  (cd "$ENGINE" && $PY run_lce.py "$C/netlist/$CHIP.json" --namespace "Dut.$NAME" -o "$C/rtl_lean/Rtl.lean.new" \
     --manifest "$C/netlist/${CHIP}_rtl_manifest.json") >> "$LOG/R.log" 2>&1 || fail "R: engine" "see $LOG/R.log"
  st=$(install_model "$C/rtl_lean/Rtl.lean.new" "$C/rtl_lean/Rtl.lean" R "Proof 1 and Proof 2")
  row "R  rtl_lean/Rtl.lean" ok "$(grep -m1 -o '[0-9]* registers' "$C/rtl_lean/Rtl.lean"), $st, $(secs $t)"
fi

# ---------------------------------------------------------------- G and P (gate netlists)
gate_model() {  # level netlist namespace dest dependents manifest-name build-name
  local lvl=$1 nl=$2 ns=$3 dest=$4 dep=$5 t; t=$(date +%s)
  [ -f "$nl" ] || fail "$lvl: netlist" "missing $nl"
  (cd "$ENGINE" && scripts/gates_from_netlist.sh "$7" "$TOP" "$ns" "$nl") > "$LOG/$lvl.log" 2>&1 \
    || fail "$lvl: engine" "see $LOG/$lvl.log"
  cp "$ENGINE/build/gates/$7/manifest.json" "$C/netlist/${CHIP}_$6_manifest.json"
  cp "$ENGINE/build/gates/$7/Model.lean" "$C/rtl_lean/$dest.new"
  local st; st=$(install_model "$C/rtl_lean/$dest.new" "$C/rtl_lean/$dest" "$lvl" "$dep")
  row "$lvl  rtl_lean/$dest" ok "$(grep -m1 -o '[0-9]* registers' "$C/rtl_lean/$dest"), $st, $(secs $t)"
}
if want "$LEVELS" G || want "$LEVELS" P; then
  if [ "$FRESH" = 1 ] || [ ! -f "$SYN_NL" ] || { want "$LEVELS" P && [ ! -f "$PNR_NL" ]; }; then
    t=$(date +%s)
    if [ "$TAG" = silean_full ]; then librelane_run silean_full > "$LOG/librelane.log" 2>&1
    else librelane_run silean_synth --to Yosys.Synthesis > "$LOG/librelane.log" 2>&1; fi \
      || fail "LibreLane ($TAG)" "see $LOG/librelane.log"
    row "LibreLane $TAG" ok "$(secs $t)"
  else
    row "LibreLane $TAG" reuse "existing run (--fresh to rerun)"
  fi
  want "$LEVELS" G && gate_model G "$SYN_NL" "Dut.${NAME}Gates" Gates.lean "Proof 2 and Proof 3" gates "$CHIP"
  want "$LEVELS" P && gate_model P "$PNR_NL" "Dut.${NAME}Routed" Routed.lean "Proof 3" routed "${CHIP}_routed"
fi

# ---------------------------------------------------------------- proof checking
axioms() {  # log -> short axiom summary
  if grep -q sorryAx "$1"; then echo "uses sorry";
  elif grep -q 'depends on axioms' "$1"; then echo "axioms: standard$(grep -q bv_decide.ax "$1" && echo ' + bv_decide replay')";
  else echo "no axiom report"; fi
}
check_generated() {  # n
  local n=$1 out fr=""; [ "$FRESH" = 1 ] && fr=--fresh
  out=$(cd "$ENGINE" && $PY scripts/check_proofs.py "$CHIP" --proofs "$n" --root "$ROOT" --jobs "$JOBS" \
          --chunks "$CHUNKS" $INV $fr 2>&1 | tee "$LOG/proof$n.log" | tail -1)
  if [[ "$out" == *": PASS"* ]]; then row "Proof $n" PASS "${out#*PASS  }"; else fail "Proof $n" "${out#*: FAIL  }"; fi
}

if want "$PROOFS" 1; then
  t=$(date +%s)
  if [ -f "$C/lean_tb/Proof1.lean" ]; then
    (cd "$ROOT" && lake build "$CHIP.lean_tb.Proof1") > "$LOG/proof1.log" 2>&1 \
      || fail "Proof 1" "see $LOG/proof1.log"
    row "Proof 1" PASS "$(axioms "$LOG/proof1.log"); $(secs $t)"
  else
    row "Proof 1" skip "no lean_tb/Proof1.lean: write the spec and its proof first"
  fi
fi
want "$PROOFS" 2 && check_generated 2
want "$PROOFS" 3 && check_generated 3

summary
