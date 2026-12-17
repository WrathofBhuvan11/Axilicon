import Hw.Refine

/-!
# `Hw.Invariant`: facts that hold on every run

An invariant holds at the start and every event keeps it, so it holds after any run.

`RefinesInv` checks a refinement only on states where both models' invariants hold.
`toRefines` turns it into an ordinary `Refines`, so the run theorems of `Hw.Refine` apply.
-/

namespace Hw

namespace Model

variable (M : Model)

/-- An invariant that every event keeps holds after any run. -/
theorem run_inv (inv : M.State → Prop) (hs : ∀ s e i, inv s → inv (M.step s e i)) :
    ∀ (s : M.State) (evs : List (M.Event × M.Input)), inv s → inv (M.run s evs) := by
  intro s evs h
  induction evs generalizing s with
  | nil => simpa [run] using h
  | cons p rest ih =>
    obtain ⟨e, i⟩ := p
    exact ih _ (hs s e i h)

/-- A property implied by an invariant holds after any run, for any input. -/
theorem always_of_inv (inv : M.State → Prop) (prop : M.State → M.Input → Prop)
    (hs : ∀ s e i, inv s → inv (M.step s e i)) (hp : ∀ s i, inv s → prop s i)
    (s : M.State) (h0 : inv s) (evs : List (M.Event × M.Input)) (i : M.Input) :
    prop (M.run s evs) i :=
  hp _ i (M.run_inv inv hs s evs h0)

/-- Two invariants together are an invariant. -/
theorem inv_and (p q : M.State → Prop) (hp : ∀ s e i, p s → p (M.step s e i))
    (hq : ∀ s e i, q s → q (M.step s e i)) :
    ∀ s e i, (p s ∧ q s) → (p (M.step s e i) ∧ q (M.step s e i)) :=
  fun s e i h => ⟨hp s e i h.1, hq s e i h.2⟩

end Model

/-- `lo` refines `hi` on states where `invHi` and `invLo` hold. -/
structure RefinesInv (hi lo : Model) where
  evMap : lo.Event → hi.Event
  inMap : lo.State → lo.Input → hi.Input
  outEq : hi.Output → lo.Output → Prop
  ρ : hi.State → lo.State → Prop
  invHi : hi.State → Prop
  invLo : lo.State → Prop
  hi_inv : ∀ sh e i, invHi sh → invHi (hi.step sh e i)
  lo_inv : ∀ sl e i, invLo sl → invLo (lo.step sl e i)
  step_ok : ∀ sh sl e i, invHi sh → invLo sl → ρ sh sl →
    ρ (hi.step sh (evMap e) (inMap sl i)) (lo.step sl e i)
  out_ok : ∀ sh sl i, invHi sh → invLo sl → ρ sh sl → outEq (hi.out sh (inMap sl i)) (lo.out sl i)

/-- The refinement whose relation is `invHi ∧ invLo ∧ ρ`. -/
def RefinesInv.toRefines {hi lo : Model} (r : RefinesInv hi lo) : Refines hi lo where
  evMap := r.evMap
  inMap := r.inMap
  outEq := r.outEq
  ρ := fun sh sl => r.invHi sh ∧ r.invLo sl ∧ r.ρ sh sl
  step_ok := fun _ _ _ _ h =>
    ⟨r.hi_inv _ _ _ h.1, r.lo_inv _ _ _ h.2.1, r.step_ok _ _ _ _ h.1 h.2.1 h.2.2⟩
  out_ok := fun _ _ _ h => r.out_ok _ _ _ h.1 h.2.1 h.2.2

end Hw
