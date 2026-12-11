import Hw.Mem
import Hw.Cdc
import Std.Tactic.BVDecide

/-!
# `Hw.MemProof`: rewriting memory operations for `bv_decide` (proof support only)

`bv_decide` sees bit vectors, not vectors of words. These lemmas let a proof turn the
memory operations of generated models into plain bit-vector terms over the words:

* `Mem.getElem_toNat`: a read at a symbolic address `m[a.toNat]` becomes an explicit
  choice over the words (`Mem.muxFrom`);
* `toNat_eq_lit`: `a.toNat = k` becomes the bit-vector equation `a = k`;
* `Mem.getElem_eq_at`, `Mem.getElem_fin_eq_at`: every word access becomes `Mem.at m i`,
  which carries no bound proof, so equal indices give identical terms (`bv_decide`
  would otherwise treat `m[2]` with two different proofs as two unknowns).

Nothing here adds to any model; every statement is a theorem about `Hw.Mem`.
-/

namespace Hw

/-- Word `a` of a memory as an explicit choice over the words: index `i` downwards. -/
def Mem.muxFrom (m : Vector (BitVec w) n) (a : BitVec k) : (i : Nat) → i < n → BitVec w
  | 0, _ => m[0]
  | i + 1, h => if a.toNat = i + 1 then m[i + 1] else Mem.muxFrom m a i (by omega)

theorem Mem.muxFrom_eq (m : Vector (BitVec w) n) (a : BitVec k) (ha : a.toNat < n) :
    ∀ i (hi : i < n), a.toNat ≤ i → Mem.muxFrom m a i hi = m[a.toNat] := by
  intro i
  induction i with
  | zero =>
    intro hi hle
    have : a.toNat = 0 := by omega
    simp [Mem.muxFrom, this]
  | succ i ih =>
    intro hi hle
    simp only [Mem.muxFrom]
    split
    · rename_i h; simp [h]
    · rename_i h; exact ih (by omega) (by omega)

theorem Mem.getElem_toNat (m : Vector (BitVec w) n) (a : BitVec k) (ha : a.toNat < n) :
    m[a.toNat] = Mem.muxFrom m a (n - 1) (by omega) :=
  (Mem.muxFrom_eq m a ha (n - 1) (by omega) (by omega)).symm

theorem toNat_eq_lit (a : BitVec w) (k : Nat) (h : k < 2 ^ w) : (a.toNat = k) = (a = BitVec.ofNat w k) := by
  apply propext; constructor
  · intro e; apply BitVec.eq_of_toNat_eq; simp [e, Nat.mod_eq_of_lt h]
  · intro e; subst e; simp [Nat.mod_eq_of_lt h]

/-- `toNat_eq_lit` with the sides swapped (`simp` may put the literal first). -/
theorem lit_eq_toNat (a : BitVec w) (k : Nat) (h : k < 2 ^ w) : (k = a.toNat) = (a = BitVec.ofNat w k) := by
  rw [← toNat_eq_lit a k h]; exact propext ⟨Eq.symm, Eq.symm⟩

/-- A word of a memory chosen by a condition. -/
theorem Mem.at_ite {c : Prop} [Decidable c] (a b : Vector (BitVec w) n) (k : Nat) :
    Mem.at (if c then a else b) k = if c then Mem.at a k else Mem.at b k := by
  split <;> rfl

/-- A word of a literal memory `#v[w0, w1, …]` (models with per-bit crossings build the
next memory this way). -/
theorem Mem.at_mk (l : List (BitVec w)) (h : (Array.mk l).size = n) (k : Nat) :
    Mem.at (Vector.mk (Array.mk l) h) k = l.getD k 0 := by
  have hs : l.length = n := by simpa using h
  unfold Mem.at
  by_cases hk : k < n
  · have hl : k < l.length := by omega
    simp [hk, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hl]
  · have hl : ¬ k < l.length := by omega
    simp [hk, List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt hl)]

/-- A word of a memory chosen by a Boolean. -/
theorem Mem.at_cond (c : Bool) (a b : Vector (BitVec w) n) (k : Nat) :
    Mem.at (bif c then a else b) k = bif c then Mem.at a k else Mem.at b k := by
  cases c <;> rfl

/-- A word after `Vector.set`: the new value where the index matches. -/
theorem Mem.at_set (v : Vector (BitVec w) n) (i : Nat) (x : BitVec w) (hi : i < n) (k : Nat) :
    Mem.at (v.set i x hi) k = if i = k then x else Mem.at v k := by
  unfold Mem.at
  by_cases hk : k < n
  · simp only [hk, dite_true, Vector.getElem_set]
  · have : i ≠ k := by omega
    simp [hk, this]

theorem Mem.get_eq (v : Vector α n) (i : Fin n) : v.get i = v[i.1] := rfl

theorem Mem.getElem_eq_at (m : Vector (BitVec w) n) (i : Nat) (h : i < n) : m[i] = Mem.at m i := by
  simp [Mem.at, h]

theorem Mem.getElem_fin_eq_at (m : Vector (BitVec w) n) (i : Fin n) : m[i] = Mem.at m i.1 := by
  simp [Mem.at, i.2]

theorem Mem.get_eq_at (m : Vector (BitVec w) n) (i : Fin n) : m.get i = Mem.at m i.1 := by
  simp [Mem.at, i.2, Mem.get_eq]

end Hw
