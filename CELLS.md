# Yosys cell coverage

The engine is a compiler from Yosys netlists to Lean. Its input language is the
**complete, closed** set of Yosys internal cells: the 93 word-level cell models in
Yosys 0.33's `simlib.v` (`/usr/share/yosys/simlib.v`, SHA-256
`ff9ce5f89725c3050902a0fde063e5dfe8ed54e4b72d9c9ee99671d8707b9178`). Every one of
them is listed below with exactly one status. Nothing is decided per chip.

| Status | Meaning |
|---|---|
| **Lean** | Transcribed from simlib into `lean/Hw/Cells.lean` (or `Hw/Mem.lean`). |
| **Refuse: latch** | Latch (`always @*`): transcribed into `Hw/Cells.lean` and validated against simlib, but placing it exactly needs combinational feedback inside an event, and simlib itself gives order-dependent results when several latch inputs change at once. Refused until that is modelled. |
| **Refuse: 4-valued** | Meaning depends on `x` as a separate value (`===`). The Lean model is two-valued (`x` = some 0 or 1), so no one-to-one mapping exists. |
| **Refuse: tri-state** | Drives `z`. |
| **Refuse: not produced** | Never emitted by the fixed elaboration script (`proc; flatten; opt_clean; memory -nomap`); only by passes we do not run. |
| **Refuse: formal** | Only appears when RTL is read for formal verification; needs an initial-state or quantifier model. |
| **Drop: no outputs** | The cell has no output port, so it cannot affect any signal; it is a check or an annotation. |

`x` results inside implemented cells (division by zero, out-of-range part
select, `$pmux` with several select bits, `0 ** negative`) take a free
`X_UNDEF` argument, which the generated model supplies as an unconstrained
input. No value is ever chosen.

| simlib line | Cell | Status | Note |
|---:|---|---|---|
| 42 | `$not` | Lean | |
| 70 | `$pos` | Lean | |
| 97 | `$neg` | Lean | |
| 124 | `$and` | Lean | |
| 154 | `$or` | Lean | |
| 184 | `$xor` | Lean | |
| 214 | `$xnor` | Lean | |
| 244 | `$reduce_and` | Lean | |
| 271 | `$reduce_or` | Lean | |
| 298 | `$reduce_xor` | Lean | |
| 325 | `$reduce_xnor` | Lean | |
| 353 | `$reduce_bool` | Lean | |
| 374 | `$shl` | Lean | shift amount always unsigned (Verilog) |
| 398 | `$shr` | Lean | A extended before the logical shift |
| 422 | `$sshl` | Lean | |
| 446 | `$sshr` | Lean | arithmetic only if `A_SIGNED` |
| 470 | `$shift` | Lean | signed negative B shifts left |
| 502 | `$shiftx` | Lean | out-of-range bits are `X_UNDEF` |
| 527 | `$fa` | Lean | |
| 554 | `$lcu` | Lean | |
| 589 | `$alu` | Lean | |
| 642 | `$lt` | Lean | |
| 666 | `$le` | Lean | |
| 690 | `$eq` | Lean | |
| 714 | `$ne` | Lean | |
| 738 | `$eqx` | Refuse: 4-valued | `===`; four-valued definition in `Hw/BV4.lean` (simulation model) |
| 762 | `$nex` | Refuse: 4-valued | `!==`; four-valued definition in `Hw/BV4.lean` |
| 786 | `$ge` | Lean | |
| 810 | `$gt` | Lean | |
| 834 | `$add` | Lean | |
| 858 | `$sub` | Lean | |
| 882 | `$mul` | Lean | |
| 906 | `$macc` | Refuse: not produced | only from `alumacc`/`booth`; its slices can read past `A` |
| 1014 | `$div` | Lean | at full width; `x` when B = 0 |
| 1046 | `$mod` | Lean | at full width; `x` when B = 0 |
| 1076 | `$divfloor` | Lean | literal transcription; `x` when B = 0 |
| 1115 | `$modfloor` | Lean | literal transcription; `x` when B = 0 |
| 1148 | `$pow` | Lean (partly) | equal signedness only; mixed signedness refused (Verilog typing not yet checked against Yosys) |
| 1177 | `$logic_not` | Lean | |
| 1198 | `$logic_and` | Lean | |
| 1222 | `$logic_or` | Lean | |
| 1246 | `$slice` | Lean | |
| 1261 | `$concat` | Lean | |
| 1276 | `$mux` | Lean | |
| 1290 | `$bmux` | Lean | |
| 1317 | `$pmux` | Lean | several select bits: `X_UNDEF` |
| 1351 | `$demux` | Lean | |
| 1372 | `$lut` | Lean | |
| 1387 | `$sop` | Lean | |
| 1415 | `$tribuf` | Refuse: tri-state | four-valued definition in `Hw/BV4.lean`; net resolution not yet |
| 1429 | `$specify2` | Drop: no outputs | timing annotation |
| 1467 | `$specify3` | Drop: no outputs | timing annotation |
| 1575 | `$specrule` | Drop: no outputs | timing annotation |
| 1604 | `$bweqx` | Refuse: 4-valued | bitwise `===`; four-valued definition in `Hw/BV4.lean` |
| 1622 | `$bwmux` | Lean | |
| 1641 | `$assert` | Drop: no outputs | could later become a proof obligation |
| 1658 | `$assume` | Drop: no outputs | could later become an assumption |
| 1675 | `$live` | Drop: no outputs | |
| 1683 | `$fair` | Drop: no outputs | |
| 1691 | `$cover` | Drop: no outputs | |
| 1699 | `$initstate` | Refuse: formal | needs an initial-state model |
| 1716 | `$anyconst` | Refuse: formal | free but constant over time |
| 1728 | `$anyseq` | Lean | a free value every cycle |
| 1743 | `$anyinit` | Refuse: formal | global-clock semantics |
| 1760 | `$allconst` | Refuse: formal | universal quantifier |
| 1772 | `$allseq` | Refuse: formal | universal quantifier |
| 1784 | `$equiv` | Refuse: formal | equivalence-checking cell |
| 1804 | `$print` | Drop: no outputs | `$display` |
| 1823 | `$sr` | Refuse: latch | level-sensitive set/reset |
| 1855 | `$ff` | Refuse: formal | global clock (`$global_clock`); only in formal flows, and only with `SIMLIB_FF` |
| 1871 | `$dff` | Lean | either clock edge |
| 1889 | `$dffe` | Lean | not produced by our script (enables stay as `$mux`) |
| 1909 | `$dffsr` | Lean | async set/clear per bit |
| 1941 | `$dffsre` | Lean | async set/clear per bit; not produced by our script |
| 1975 | `$adff` | Lean | async reset |
| 1999 | `$aldff` | Lean | async load |
| 2023 | `$sdff` | Lean | not produced by our script (sync resets stay as `$mux`) |
| 2047 | `$adffe` | Lean | async reset; not produced by our script |
| 2072 | `$aldffe` | Lean | async load; not produced by our script |
| 2097 | `$sdffe` | Lean | not produced by our script |
| 2122 | `$sdffce` | Lean | not produced by our script |
| 2149 | `$dlatch` | Refuse: latch | |
| 2167 | `$adlatch` | Refuse: latch | not produced by our script |
| 2190 | `$dlatchsr` | Refuse: latch | not produced by our script |
| 2223 | `$fsm` | Refuse: not produced | only after `fsm_extract` |
| 2317 | `$memrd` | Refuse: not produced | merged into `$mem_v2` by `memory -nomap` |
| 2340 | `$memrd_v2` | Refuse: not produced | merged into `$mem_v2` |
| 2370 | `$memwr` | Refuse: not produced | merged into `$mem_v2` |
| 2394 | `$memwr_v2` | Refuse: not produced | merged into `$mem_v2` |
| 2421 | `$meminit` | Refuse: not produced | merged into `$mem_v2` |
| 2444 | `$meminit_v2` | Refuse: not produced | merged into `$mem_v2` |
| 2468 | `$mem` | Refuse: not produced | `memory -nomap` emits `$mem_v2` |
| 2555 | `$mem_v2` | Lean (`Hw/Mem.lean`) | supported subset; see `lce/memory.py` |

**Counts:** placed by the engine 60 (48 combinational cells and 11 flip-flops in
`Hw/Cells.lean`, plus `$mem_v2`); Refuse 24 (4-valued 3, tri-state 1, not produced 9,
formal 7, latch 4; mixed-sign `$pow` is refused too); Drop 9.

## Status of the implementation

* **Step 1 (done):** `lean/Hw/Cells.lean` holds the 48 combinational cells.
  Hand-worked spot checks pass; they are a sanity check, not validation.
* **Step 2 (done):** the Python backend is purely structural. It emits
  `Hw.Cells.<cell> <parameters> <ports>`, with parameter and port order taken from
  `lce/cell_interface.json`, which `scripts/gen_interface.py` generates from simlib's
  module headers, `Hw/Cells.lean` and this file. Refusal messages quote the status
  and note in the table above.
* **Step 3 (done):** `scripts/validate_cells.sh` (12 parameter sets × 12 input vectors
  per cell, seed 2026). Every result is a Lean theorem proved `by decide`, i.e. checked by
  the kernel: **9,648 cases, 0 failing, all 48 combinational cells** (`$anyseq` included;
  earlier notes said 47). References: `simlib.v` simulated by
  iverilog (Lean must match exactly; `x` bits must be `X_UNDEF`'s bits, tested with three
  `X_UNDEF` values), and Yosys `eval` (compared bit by bit with simlib: no conflicts).
  Notes: for `$pmux` with several select bits, `eval` is more defined than simlib (only
  differing bits are `x`); the free `X_UNDEF` covers both. `$bwmux` crashes Yosys 0.33's
  `eval` (assertion in `kernel/calc.cc:706`) and `$anyseq` cannot be evaluated by `eval`;
  both are checked against simlib only. Yosys's internal-cell checker rejects mixed
  signedness on bitwise/arithmetic/comparison cells, `B_SIGNED=1` on `$shl $shr $sshl $sshr`,
  `A_SIGNED=1` on `$shiftx`, and `OFFSET+Y_WIDTH > A_WIDTH` on `$slice`, so valid netlists
  never contain those.
* **Step 4, part 1 (done): storage cells.** The 11 flip-flops and 4 latches are in
  `Hw/Cells.lean` (see that section for the calling convention: edge ports as
  `X_OLD X`, current `Q` last). `scripts/validate_storage.sh` simulates simlib's own
  modules in iverilog through random runs of events (12 parameter sets × 24 events per
  cell, seed 2026) and turns every event into a theorem proved `by decide`: **3,972
  events, 0 failing, all 15 cells.** An event is one edge-port bit toggling, or a
  change of a flip-flop's other inputs, or one bit of a latch input toggling. A first
  run that changed several latch inputs at once failed on 2 events: simlib itself gives
  an order-dependent result there (a zero-delay race between its internal wires), so
  the latch test now changes one bit per event.
* **Step 4, part 2 (done): the event model** (`EVENT_MODEL.md`, `lce/emit.py`). Every
  flip-flop is placed through its `Hw.Cells` definition: each input bit wired to a clock or
  async control is an event, a toggle of it is one `step`, and its level is in `State`.
  Several clocks, both edges, async reset, load, set and clear, memories with ports on
  several clocks, and the clock-domain crossing rule (free old/new choice per bit, `Hw/Cdc.lean`)
  are in. Refused, each with its reason: a clock or async control driven by logic or a register
  (this includes proc's `$dffsr`, whose set/clear come from gates), a cell whose data reads
  the input that clocks it (a Verilog race), transparency or collision-x between memory ports
  on different clock edges, and latches. Memories are checked against simlib's `$mem_v2` by
  `scripts/validate_memory.py`, and every chip model against a simulation of its netlist by
  `scripts/lockstep.py` (results in `STATUS.md`, written by `scripts/check_all.sh`).

## Four-valued model (`lean/Hw/BV4.lean`)

The hardware model above is two-valued: an undefined bit is a free 0-or-1 input, which is
what silicon does. `Hw/BV4.lean` adds Verilog's simulation values X and Z as a second,
separate model. It does not change the hardware model or the refusals above.

* `BV4 n`: two `BitVec`s per vector (Verilog's own encoding): 0 = (0,0), 1 = (1,0),
  Z = (0,1), X = (1,1). `BitVec` embeds into it (`↑b`), `BV4.Known` is the X/Z-free
  subtype, `toBitVec?` comes back down only when no bit is X or Z, and `Refines b v`
  says the 0/1 vector `b` is one of those `v` stands for.
* `Hw.Cells4`: 36 cells so far, with the same arguments as `Hw.Cells`: bitwise,
  reductions, logic, comparisons, arithmetic, shifts, `$slice $concat $mux $bwmux`, and
  the four cells only this model can express: `$eqx $nex $bweqx $tribuf`.
* Checked by `scripts/validate_cells4.sh`: simlib run in iverilog with inputs that mix
  0, 1, X and Z (every case a theorem proved `by decide`), and, per parameter set, a
  bridge theorem proved by `bv_decide` for every value of those widths: if 0/1 inputs
  refine the four-valued inputs, the two-valued result refines the four-valued one.
  The first run found one error in the four-valued `?:` rule (Z with Z must stay Z);
  it is fixed.
* Not yet: the remaining cells (`$div $mod $pow $shift $shiftx $pmux $bmux $demux $lut
  $sop $alu $fa $lcu`...), storage cells, and an engine mode that emits a four-valued
  model, with net resolution for tri-state nets.
