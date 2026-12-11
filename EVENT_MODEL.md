# Event model (step 4)

Status: implemented (`lce/emit.py`, `lean/Hw/Cdc.lean`) and checked: storage cells
against simlib (`scripts/validate_storage.sh`), memories against simlib's `$mem_v2`
(`scripts/validate_memory.py`), and every chip model against a simulation of its own
netlist (`scripts/lockstep.py`). Results: `STATUS.md` (written by `scripts/check_all.sh`). Nothing here recognises design
intent; every rule reads only the netlist.

## What our Yosys script produces

`proc; flatten; opt_clean; memory -nomap` was run on a probe with every common
register style. Only five storage cells appear:

| RTL style | Cell |
|---|---|
| `always @(posedge clk)`, with or without enable or sync reset | `$dff` (enable and sync reset stay as `$mux` in front, since `opt_dff` never runs) |
| `negedge clk` | `$dff` with `CLK_POLARITY=0` |
| async reset to a constant, active high or low | `$adff` (`ARST_POLARITY` 1 or 0, input port wired straight to `ARST`) |
| async reset to a signal | `$aldff` |
| async set and clear on the same register | `$dffsr`, with `SET`/`CLR` driven by gates that proc builds |
| incomplete combinational `always` | `$dlatch` (a latch with reset becomes `$dlatch` plus gates) |

The other ten storage cells come only from passes we do not run. They are
transcribed anyway, because coverage is the whole library.

The four chips use `$dff`, `$adff` and `$mem_v2` only.

## Semantics source

The cells follow `simlib.v`, which is Verilog's own meaning of the RTL. Async
reset, load, set and clear act on the edge of the control signal. Yosys's `sim`
pass and its flip-flop helper (`FfData`) may treat async load, set and clear as
levels instead. If they do, the two disagree in two corner cases:
- **`$aldff`:** `AD` changes while `ALOAD` stays active.
- **`$dffsr`:** `CLR` is released while `SET` stays active.

This has to be checked against the 0.33 source. For `$adff` the two views
always agree, since the reset value is a constant. Where they differ, the gate
netlist will follow the level view, so Proof 2 is where such a mismatch would
show up.

## Shape of the generated model

* **Trigger inputs.** A trigger input is an input-port bit wired directly to an
  edge port (`CLK`, `ARST`, `ALOAD`, `SET`, `CLR`) of some storage cell or
  memory port. `State` keeps the current level of each trigger input.
* **Events.** `inductive Event` has one constructor per trigger input. An
  event toggles that input.
* **Step function.** It has the form `step : State → Event → Input → State`, one
  `on_<input>` function per event.
  `Input` holds every other input port and the free `x_` values, fresh for each
  event. A run is any list of events.
* **Event body.** For each event, the step calls every storage cell wired to
  that bit, through its `Hw.Cells` definition, with the bit's level before and
  after the toggle. The Lean definition decides whether the cell fires (edge
  direction, polarity). Cells not wired to the bit keep their value.
* **Outputs.** `rtlOut` stays as it is.
* **Single-clock designs** get the same shape. A rising edge is `step s .clk i`
  from a state with `s.clk = 0`. The old `rtlStep` is gone, and the counter
  spec proof is restated against `step` (rising and falling edge).
* **Initial state.** The initial state is free, trigger levels included
  (power-up). Verilog's time-0 `x` to `1` edges are a simulation artefact and
  are not modelled.

## Refused in the first version (fail-closed)

* **Edge port driven by logic or by a register.** This covers gated and divided
  clocks, and proc's `$dffsr` whose `SET`/`CLR` come from gates. Edges of such
  a net can glitch in zero-delay simulation, and a register-driven clock needs
  cascaded events.
* **A cell that fires on an event and also reads that trigger bit** through its
  data, enable or reset logic. Verilog leaves the order open here: a zero-delay
  race.
* **Latches.** A latch reacts to every input, so it needs combinational
  feedback. When several latch inputs change at once, simlib's result depends
  on the simulator's update order; `validate_storage` hit exactly this. A latch
  model will need a free choice there, or a refusal.

## Clock-domain crossings

This rule extends the plan (§3.6) in two places, marked below.

* A storage element `s` (register, memory, clocked read port) is a crossing
  source for event `e` when some storage cell or memory port updated at `e`
  reads `s`, and `s` can be changed by an event other than `e`.
* For each crossing pair (source `s`, reading event `e`), `State` keeps a shadow
  `old_s_e`: per bit, the value `e` may still catch. After each `e` event it is set
  to the settled value; when another event changes `s`, `Hw.track` keeps, for the
  bits that change, their value from before the change. So only the first `e` edge
  after a change sees two candidates; later edges see `old = cur`. This is the same
  as a "changed since `e` last occurred" flag plus the previous value, without the
  flag. **(Extension 1.)** Only the first
  reading edge after a change can catch the change in its setup window. A later
  edge comes at least one period after it and sees the settled value. Without
  the flag a synchroniser could keep reading a stale value forever.
* **(Extension 3, 2026-12-02.)** The same argument from the source's side: only
  the most recent change of `s` before an `e` edge can be in that edge's window.
  When a clock edge of `s`'s own clock changes `s` (`Hw.trackClk`), the shadow
  becomes the value from before this change, for every bit. A bit that changed at
  an earlier edge of the same clock changed at least one clock period before this
  edge, and so before the `e` edge; it has settled. A change by an earlier
  asynchronous reset has settled too: a clock edge can change `s` only after the
  reset was released, at least its recovery time before the edge (checked by
  static timing analysis, like every recovery and removal time here). An edge that changes nothing
  leaves the shadow as it is. An asynchronous control (reset, set, load) can come
  any time after the last clock edge, so its change keeps the per-bit rule above
  (`Hw.track`). The clock of a flip-flop is its first edge port (Yosys cells:
  `CLK`; Liberty cells: `gen_liberty.py` puts the `clocked_on` pin first); every
  change of a memory or a clocked read port is a clock edge. Without this rule a
  Gray-coded pointer that moved twice between two reading edges could be captured
  as a value it never held, which silicon cannot do; the FIFO's spec found it
  (`../chip_datasets/afifo/lean_tb/VPLAN.md`, finding T1).
* At event `e`, every cell `c` that reads a flagged source `s` sees
  `capture s_prev s m`, where the mask `m` is a free input of `s`'s width.
  There is one mask per pair (`c`, `s`). **(Extension 2.)** Two registers that
  sample the same source bit can settle differently; this catches the "one
  signal into two synchronisers" bug. The capture is applied at the source, so
  logic between the source and `c` can also show glitches, as it can in
  silicon. The part of `c`'s input logic that depends on `s` is emitted once
  per `c`.
* **Async reset assertion counts as a change.** A register reset by `ARST` and
  read on its own clock gets the choice only on the first clock edge after the
  reset event. Same-clock logic with no async event in between stays exact.
* A memory read is a pure selection, so its capture is applied to the word
  read (mask of word width). This equals a per-bit choice over the whole
  memory.

## Memories across clocks

`memory.py` assumes one clock. In the event model, each write port and each
clocked read port belongs to the event of its own clock bit. Write ports on
different clocks never collide, because they fire on different events.
Transparency is defined only between ports on the same clock. A read in
another domain is a crossing as above. afifo's memory is written on `wclk` and
read through a port registered on `i_rclk`.

## Order of work (all done)

1. ~~Storage cells in Lean, validated against simlib.~~
2. ~~Emitter: triggers, `Event`, `step`, storage cells through `storage_call`; `$dff`
   left Python. The three single-clock chips and the counter proof were rebuilt.~~
3. ~~Crossing rule (shadows, masks).~~
4. ~~Memories with several clocks (and either clock edge); afifo compiles.~~
5. ~~Lockstep of every chip against its netlist simulation; memories against simlib.~~

Still refused, by the rules above: latches, clocks or async controls driven by logic or
by a register, and same-event races.
