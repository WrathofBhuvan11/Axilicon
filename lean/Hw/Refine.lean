/-!
# `Hw.Refine`: one model refines another (Proofs 2 and 3)

Every generated model has the same shape: a `State`, an `Event` type (one
constructor per clock or asynchronous input), an `Input` (data inputs and free
values), `step`, and `rtlOut`. `Hw.Model` packages that shape so the refinement
argument is written and proved once, for any pair of models.

Proof 2 compares the gate model `G` (from synthesis) with the RTL model `R`
(from elaboration); Proof 3 compares the routed model with `G`. In both, the
lower model (gates, or routed) must only do things the upper model allows:

* `evMap` sends each lower event to the upper event it stands for (the same
  clock or reset input);
* `inMap` gives the upper model's input for a lower input. The upper model may
  have free values the lower one lacks (`x_...` results that synthesis fixed),
  so `inMap` is where a choice for them is made, as a witness;
* `ρ` relates upper and lower states (register to register, memory word to
  flop bank). It is proposed mechanically and proved here, never trusted.

`Refines.step_ok` and `Refines.out_ok` are the obligations per design: from
related states, one event keeps them related, and the outputs agree. `Refines.run` then gives the
result for every run, by induction over the list of events.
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

/-- `lo` refines `hi` under the given maps: every lower step is matched by an
upper step from related states, with equal outputs. -/
structure Refines (hi lo : Model) where
  evMap : lo.Event → hi.Event
  inMap : lo.State → lo.Input → hi.Input
  outEq : hi.Output → lo.Output → Prop
  ρ : hi.State → lo.State → Prop
  /-- Per-design obligation 1 (proved cut by cut): one event keeps the states related. -/
  step_ok : ∀ sh sl e i, ρ sh sl → ρ (hi.step sh (evMap e) (inMap sl i)) (lo.step sl e i)
  /-- Per-design obligation 2: related states give equal outputs. -/
  out_ok : ∀ sh sl i, ρ sh sl → outEq (hi.out sh (inMap sl i)) (lo.out sl i)

namespace Refines

variable {hi lo : Model} (r : Refines hi lo)

/-- The upper run that a lower run is matched by. -/
def lift : lo.State → List (lo.Event × lo.Input) → List (hi.Event × hi.Input)
  | _, [] => []
  | sl, (e, i) :: rest => (r.evMap e, r.inMap sl i) :: lift (lo.step sl e i) rest

/-- Every run of the lower model is matched by a run of the upper model that
stays related at every step. -/
theorem run (sh : hi.State) (sl : lo.State) (h : r.ρ sh sl) :
    ∀ evs : List (lo.Event × lo.Input), r.ρ (hi.run sh (r.lift sl evs)) (lo.run sl evs) := by
  intro evs
  induction evs generalizing sh sl with
  | nil => simpa [Model.run, lift] using h
  | cons p rest ih =>
    obtain ⟨e, i⟩ := p
    exact ih _ _ (r.step_ok sh sl e i h)

/-- …and the outputs agree after every prefix of the run. -/
theorem run_out (sh : hi.State) (sl : lo.State) (h : r.ρ sh sl)
    (evs : List (lo.Event × lo.Input)) (i : lo.Input) :
    r.outEq (hi.out (hi.run sh (r.lift sl evs)) (r.inMap (lo.run sl evs) i)) (lo.out (lo.run sl evs) i) :=
  r.out_ok _ _ i (r.run sh sl h evs)

end Refines

end Hw
