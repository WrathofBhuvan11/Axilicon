# Yosys cell coverage

The engine is a compiler from Yosys netlists to Lean. 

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
