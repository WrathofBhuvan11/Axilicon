/-!
# `Hw.Refine`: one model refines another (Proofs 2 and 3)

`Hw.Model` packages the shape every generated model has, so the refinement argument
is proved once. The lower model (gates or routed) may only do what the upper one allows:

* `evMap` maps each lower event to the upper event for the same input;
* `inMap` gives the upper input for a lower input, including a witness for the upper
  model's free `x_...` values;
* `ρ` relates states. It is proposed by the generator and checked, never trusted.

Each design proves `step_ok` and `out_ok`; `Refines.run` extends them to every run.
-/

namespace Hw

/-- The shape every generated model has. -/
structure Model where
  State : Type
  Event : Type
  Input : Type
  Output : Type
  step : State → Event → Input → State
  out : State → Input → Output

namespace Model

/-- The state after a run: a list of (event, input) pairs, applied in order. -/
def run (M : Model) (s : M.State) : List (M.Event × M.Input) → M.State
  | [] => s
  | (e, i) :: rest => M.run (M.step s e i) rest

end Model

/-- `lo` refines `hi`: from related states every lower step has a related upper
step, with equal outputs. -/
structure Refines (hi lo : Model) where
  evMap : lo.Event → hi.Event
  inMap : lo.State → lo.Input → hi.Input
  outEq : hi.Output → lo.Output → Prop
  ρ : hi.State → lo.State → Prop
  /-- Obligation 1, proved cut by cut: one event keeps states related. -/
  step_ok : ∀ sh sl e i, ρ sh sl → ρ (hi.step sh (evMap e) (inMap sl i)) (lo.step sl e i)
  /-- Obligation 2: related states give equal outputs. -/
  out_ok : ∀ sh sl i, ρ sh sl → outEq (hi.out sh (inMap sl i)) (lo.out sl i)

namespace Refines

variable {hi lo : Model} (r : Refines hi lo)

/-- The upper run that a lower run is matched by. -/
def lift : lo.State → List (lo.Event × lo.Input) → List (hi.Event × hi.Input)
  | _, [] => []
  | sl, (e, i) :: rest => (r.evMap e, r.inMap sl i) :: lift (lo.step sl e i) rest

/-- Every lower run is matched by an upper run that stays related. -/
theorem run (sh : hi.State) (sl : lo.State) (h : r.ρ sh sl) :
    ∀ evs : List (lo.Event × lo.Input), r.ρ (hi.run sh (r.lift sl evs)) (lo.run sl evs) := by
  intro evs
  induction evs generalizing sh sl with
  | nil => simpa [Model.run, lift] using h
  | cons p rest ih =>
    obtain ⟨e, i⟩ := p
    exact ih _ _ (r.step_ok sh sl e i h)

/-- …with equal outputs after every prefix. -/
theorem run_out (sh : hi.State) (sl : lo.State) (h : r.ρ sh sl)
    (evs : List (lo.Event × lo.Input)) (i : lo.Input) :
    r.outEq (hi.out (hi.run sh (r.lift sl evs)) (r.inMap (lo.run sl evs) i)) (lo.out (lo.run sl evs) i) :=
  r.out_ok _ _ i (r.run sh sl h evs)

end Refines

end Hw
