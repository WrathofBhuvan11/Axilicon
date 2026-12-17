import Hw.Mem


/-!
# Clock-domain crossings

Verilog reads another domain's register exactly; silicon can catch a bit mid-change.
For each (source, reading event) the model keeps a shadow `old`, and the reader
sees `capture old cur m`: per bit old or current, chosen by a free mask `m`.

* After the reading event the shadow settles to the current value.
* An active edge of the source's own clock: `trackClk` sets the shadow to the
  value before this edge, for every bit. Older changes happened a full period
  earlier and settled. Other toggles of that clock leave the shadow as it is.
* An async control (reset, set, load): `track` keeps, per bit, the value before
  that bit's own change, since earlier changes may still be in the window.

All-ones masks give plain Verilog values. See `EVENT_MODEL.md`.
-/

namespace Hw

/-- Per bit: `old` where `m` is 0, `cur` where `m` is 1. -/
def capture (old cur m : BitVec w) : BitVec w := (old &&& ~~~m) ||| (cur &&& m)

/-- Shadow update for `cur → next`: changing bits keep their old value, others
keep the old shadow. -/
def track (old cur next : BitVec w) : BitVec w :=
  let ch := cur ^^^ next
  (old &&& ~~~ch) ||| (cur &&& ch)

/-- Shadow update on a toggle of the source's clock: `cur`, the value before the
toggle, if it is an active edge (`fires`), else unchanged. The same for a word and
for each of its bits, and for a memory. -/
def trackClk {α : Type} (fires : Bool) (old cur : α) : α :=
  if fires then cur else old

/-- `capture` for every word of a memory (a mask per memory bit). -/
def Mem.capture (old cur m : Mem n w) : Mem n w :=
  Vector.ofFn fun k => Hw.capture old[k] cur[k] m[k]

/-- `track` for every word of a memory. -/
def Mem.track (old cur next : Mem n w) : Mem n w :=
  Vector.ofFn fun k => Hw.track old[k] cur[k] next[k]

theorem capture_allOnes (old cur : BitVec w) : capture old cur (BitVec.allOnes w) = cur := by
  ext k hk; simp [capture]

theorem capture_same (x m : BitVec w) : capture x x m = x := by
  ext k hk; simp [capture]; cases x[k] <;> cases m[k] <;> simp

end Hw
