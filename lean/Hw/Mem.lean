/-!
# Memories

Each Yosys `$mem_v2` becomes one `Hw.Mem n w` field (`n` words of `w` bits). Generated
code uses only these operations, each following simlib:

* `Mem.read`: the word at an address.
* `Mem.write`: bits with enable 1 change.
* `Mem.collide`: two ports writing the same bits on one edge get a free value.
* `bypass`: a transparent read sees a same-edge write.

Addresses carry an in-range proof; memories that could go out of range are refused.
-/

namespace Hw

/-- A memory of `n` words, `w` bits each. -/
abbrev Mem (n w : Nat) := Vector (BitVec w) n

/-- A `k`-bit address is in range for `n` words whenever `2^k ≤ n`. -/
theorem inRange {k n : Nat} (a : BitVec k) (h : 2 ^ k ≤ n) : a.toNat < n :=
  Nat.lt_of_lt_of_le a.isLt h

/-- Merge `d` into `old` where `en` is 1 (Yosys write enables are per bit). -/
@[inline] def merge (old d en : BitVec w) : BitVec w := (old &&& ~~~en) ||| (d &&& en)

/-- Read port: the word at address `a`. -/
def Mem.read (m : Mem n w) (a : BitVec k) (h : a.toNat < n) : BitVec w := m[a.toNat]

/-- Word `i` without a bound proof (the engine only emits `i < n`), so equal
indices give identical terms in proofs. -/
def Mem.at (m : Vector (BitVec w) n) (i : Nat) : BitVec w := if h : i < n then m[i] else 0

/-- Write port: the bits of `d` whose enable bit is 1 replace those of word `a`. -/
def Mem.write (m : Mem n w) (a : BitVec k) (h : a.toNat < n) (d en : BitVec w) : Mem n w :=
  m.set a.toNat (merge m[a.toNat] d en)

/-- Two same-edge writes with no priority: bits both enable at the same address
take the free value. -/
def Mem.collide (m : Mem n w) (a : BitVec k) (_ha : a.toNat < n) (b : BitVec j)
    (hb : b.toNat < n) (ea eb x : BitVec w) : Mem n w :=
  if a.toNat = b.toNat then m.write b hb x (ea &&& eb) else m

/-- Transparent read: a same-edge write to the read address shows its new bits. -/
def bypass (old : BitVec w) (ra : BitVec k) (wa : BitVec j) (d en : BitVec w) : BitVec w :=
  if ra.toNat = wa.toNat then merge old d en else old

/-! ## Basic laws, for proofs about generated models -/

theorem merge_allOnes (old d : BitVec w) : merge old d (BitVec.allOnes w) = d := by
  simp [merge]

theorem merge_zero (old d : BitVec w) : merge old d 0 = old := by
  simp [merge]

theorem read_write_same (m : Mem n w) (a : BitVec k) (h : a.toNat < n) (d en : BitVec w) :
    (m.write a h d en).read a h = merge (m.read a h) d en := by
  simp [Mem.read, Mem.write]

theorem read_write_other (m : Mem n w) (a : BitVec k) (ha : a.toNat < n) (b : BitVec j)
    (hb : b.toNat < n) (d en : BitVec w) (hne : a.toNat ≠ b.toNat) :
    (m.write a ha d en).read b hb = m.read b hb := by
  simp [Mem.read, Mem.write, hne]

end Hw
