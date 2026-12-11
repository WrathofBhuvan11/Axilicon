import Hw.Mem


/-!
# Clock-domain crossings in generated models

Verilog has no metastability: a register on one clock reads whatever value a
register on another clock holds at that instant. Silicon can catch a bit while
it changes. The engine models that with one fixed rule, applied to every read of
a storage element that some other event can change (see `EVENT_MODEL.md`):

* the model keeps, per (source, reading event), a shadow value `old`: the
  source as that event could last have seen it settled;
* the reading cell sees `capture old cur m`, bit by bit the old or the current
  value, chosen by a free mask `m` (an input of the model);
* after the reading event the shadow becomes the settled value;
* when a clock edge of the source changes it, `trackClk` sets the shadow to the
  value from before this change: only the bits changing now can still be caught.
  A bit that changed at an earlier edge of the same clock changed at least one
  clock period before this edge, so before the reading edge, and has settled;
* when an asynchronous control (reset, set, load) changes the source, `track`
  keeps, per bit, the value from before the bit's own change. An asynchronous
  event can come any time after the last clock edge, so earlier changes may still
  be in the reading edge's window.

With every mask all ones the reads are exactly the plain Verilog values.
-/

namespace Hw

/-- Per bit: `old` where `m` is 0, `cur` where `m` is 1. -/
def capture (old cur m : BitVec w) : BitVec w := (old &&& ~~~m) ||| (cur &&& m)

/-- Shadow update when the source goes from `cur` to `next`: the bits that change
now keep their value from before the change; the others keep the old shadow. -/
def track (old cur next : BitVec w) : BitVec w :=
  let ch := cur ^^^ next
  (old &&& ~~~ch) ||| (cur &&& ch)

/-- Shadow update when a clock edge of the source moves it from `cur` to `next`:
if anything changes, the shadow becomes `cur` (only the bits changing now keep a
choice); if nothing changes, the shadow stays. -/
def trackClk (old cur next : BitVec w) : BitVec w :=
  if cur = next then old else cur

/-- `capture` for every word of a memory (a mask per memory bit). -/
def Mem.capture (old cur m : Mem n w) : Mem n w :=
  Vector.ofFn fun k => Hw.capture old[k] cur[k] m[k]

/-- `track` for every word of a memory. -/
def Mem.track (old cur next : Mem n w) : Mem n w :=
  Vector.ofFn fun k => Hw.track old[k] cur[k] next[k]

/-- `trackClk` for a memory: a write edge that changes any word settles every
earlier write (same argument as for a register). -/
def Mem.trackClk (old cur next : Mem n w) : Mem n w :=
  if cur = next then old else cur

theorem capture_allOnes (old cur : BitVec w) : capture old cur (BitVec.allOnes w) = cur := by
  ext k hk; simp [capture]

theorem capture_same (x m : BitVec w) : capture x x m = x := by
  ext k hk; simp [capture]; cases x[k] <;> cases m[k] <;> simp

end Hw
