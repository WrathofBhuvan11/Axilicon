import Hw.Cells

/-!
# `Hw.PmuxProof`: `$pmux` with a symbolic select, for `bv_decide` (proof support only)

`Hw.Cells.pmux` picks slice `Nat.log2 S.toNat` of `B` when `S` is one-hot. `bv_decide`
cannot bit-blast `Nat.log2` of a symbolic value, so a proof whose select is not a
literal gets stuck. `pmux_eq` restates the cell with a priority chain over the select
bits (`selFrom`), which unfolds to plain bit tests when the select width is a numeral.
For a one-hot select the chain picks the same slice. Nothing here changes a cell or a
model: `pmux_eq` is a theorem about `Hw.Cells.pmux`.
-/

namespace Hw

/-- Slices `k, k+1, …, k+m-1` of `B`, the first whose select bit is set; 0 if none. -/
def selFrom (W n : Nat) (B : BitVec (W * n)) (S : BitVec n) : Nat → Nat → BitVec W
  | _, 0 => 0
  | k, m + 1 => if S.getLsbD k then B.extractLsb' (k * W) W else selFrom W n B S (k + 1) m

/-- A nonzero `s` with `s &&& (s - 1) = 0` is a power of two: its only set bit is `log2 s`. -/
theorem testBit_one_hot {s : Nat} (h0 : s ≠ 0) (h1 : s &&& (s - 1) = 0) (j : Nat) :
    s.testBit j = decide (j = s.log2) := by
  have hle : 2 ^ s.log2 ≤ s := Nat.log2_self_le h0
  have hlt : s < 2 ^ (s.log2 + 1) := Nat.lt_log2_self
  have hpow : s = 2 ^ s.log2 := by
    apply Nat.le_antisymm _ hle
    apply Nat.le_of_not_lt
    intro hgt
    have hp : 0 < 2 ^ s.log2 := Nat.two_pow_pos _
    have hlt' : s < 2 * 2 ^ s.log2 := by rw [Nat.pow_succ] at hlt; omega
    have bit : ∀ x, 2 ^ s.log2 ≤ x → x < 2 * 2 ^ s.log2 → x.testBit s.log2 = true := by
      intro x h1x h2x
      have hd : x / 2 ^ s.log2 = 1 := Nat.div_eq_of_lt_le (by omega) (by omega)
      unfold Nat.testBit; rw [Nat.shiftRight_eq_div_pow, hd]; decide
    have b1 := bit s (by omega) hlt'
    have b2 := bit (s - 1) (by omega) (by omega)
    have : (s &&& (s - 1)).testBit s.log2 = true := by rw [Nat.testBit_and, b1, b2]; rfl
    rw [h1, Nat.zero_testBit] at this
    exact absurd this (by decide)
  have e : s.testBit j = (2 ^ s.log2).testBit j := congrArg (Nat.testBit · j) hpow
  rw [e, Nat.testBit_two_pow]
  by_cases h : s.log2 = j
  · simp [h]
  · have h' : ¬ j = s.log2 := fun e => h e.symm
    simp [h, h']

/-- The chain picks slice `L` when select bit `L` is the only one set and `L` is in range. -/
theorem selFrom_one_hot (W n : Nat) (B : BitVec (W * n)) (S : BitVec n) (L : Nat)
    (hS : ∀ j, S.getLsbD j = decide (j = L)) :
    ∀ m k, k ≤ L → L < k + m → selFrom W n B S k m = B.extractLsb' (L * W) W := by
  intro m
  induction m with
  | zero => intro k h1 h2; omega
  | succ m ih =>
    intro k h1 h2
    simp only [selFrom]
    by_cases hk : k = L
    · subst hk; simp [hS]
    · have : S.getLsbD k = false := by rw [hS]; simp [hk]
      rw [this]; simp only [Bool.false_eq_true, ↓reduceIte]
      exact ih (k + 1) (by omega) (by omega)

/-- `$pmux` as a priority chain over its select bits (equal to the cell for every input). -/
theorem pmux_eq (W n : Nat) (A : BitVec W) (B : BitVec (W * n)) (S : BitVec n) (X : BitVec W) :
    Cells.pmux W n A B S X =
      if S == 0#n then A else if (S &&& (S - 1#n)) == 0#n then selFrom W n B S 0 n else X := by
  unfold Cells.pmux
  by_cases h0 : S = 0#n
  · simp [h0]
  · have h0' : (S == 0#n) = false := by simpa using h0
    rw [h0']
    simp only [Bool.false_eq_true, ↓reduceIte]
    by_cases h1 : (S &&& (S - 1#n)) = 0#n
    · have h1' : ((S &&& (S - 1#n)) == 0#n) = true := by simpa using h1
      rw [h1']
      simp only [↓reduceIte]
      have hs0 : S.toNat ≠ 0 := fun h => h0 (BitVec.eq_of_toNat_eq (by simp [h]))
      have hn : 0 < n := by
        rcases Nat.eq_zero_or_pos n with hn | hn
        · subst hn; exact absurd (BitVec.eq_of_toNat_eq (by have := S.isLt; simp at this ⊢; omega)) h0
        · exact hn
      have hsub : (S - 1#n).toNat = S.toNat - 1 := by
        rw [BitVec.toNat_sub]
        have h1n : (1#n).toNat = 1 := by
          simp only [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (Nat.one_lt_two_pow (by omega))
        rw [h1n]
        have hlt := S.isLt
        have : 2 ^ n - 1 + S.toNat = (S.toNat - 1) + 2 ^ n := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      have hand : S.toNat &&& (S.toNat - 1) = 0 := by
        have := congrArg BitVec.toNat h1
        rw [BitVec.toNat_and, hsub] at this
        simpa using this
      have hS : ∀ j, S.getLsbD j = decide (j = S.toNat.log2) := by
        intro j; exact testBit_one_hot hs0 hand j
      have hL : S.toNat.log2 < n := (Nat.log2_lt hs0).2 S.isLt
      exact (selFrom_one_hot W n B S _ hS n 0 (by omega) (by omega)).symm
    · have h1' : ((S &&& (S - 1#n)) == 0#n) = false := by simpa using h1
      rw [h1']
      simp only [Bool.false_eq_true, ↓reduceIte]

end Hw
