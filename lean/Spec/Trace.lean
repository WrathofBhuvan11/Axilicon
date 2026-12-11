import Hw.Refine

/-!
# `Spec.Trace`: how a specification looks at a run

A specification never reads a model's internal state. It sees one *view* per
event: which edge the event is, the port values during it, and the outputs
before and after it. A *binding* (one small file per model, R, G or P) turns a
model's state, event and input into that view, so the same specification is
checked against every level.

Properties come in two forms.

* **Monitored properties.** A monitor is a state machine over views, written
  from the documentation (a scoreboard, a reference queue). Each step lists the
  checks it fails, tagged by property. A run satisfies property `k` when the
  monitor gets through it with no failed `k` check. A monitor may be
  nondeterministic: where the documentation leaves a choice to the design (which
  of two identical requests a crossbar forwarded first), every choice is kept,
  and the run passes if one of them passes.
* **Two-run properties** (non-interference). Two runs whose inputs differ only
  in a secret must look the same to an observer. These cannot be monitored on
  one run, so they are stated directly over pairs of runs.

Every property quantifies over all start states (power-up is free) and over all
inputs, which in a generated model include the free `x_...` values and the
clock-domain-crossing masks `m_...`. A property proved for every mask holds for
every way a capturing flip-flop can resolve.
-/

namespace Spec

/-- The views of a run: `f s e i` sees the state before each event. -/
def views (M : Hw.Model) {V : Type} (f : M.State → M.Event → M.Input → V) :
    M.State → List (M.Event × M.Input) → List V
  | _, [] => []
  | s, (e, i) :: rest => f s e i :: views M f (M.step s e i) rest

/-- A monitor over views `V` whose checks are tagged by `C`. `step` returns every
successor state with the checks that successor fails. -/
structure Monitor (V C : Type) where
  St : Type
  init : St
  beq : St → St → Bool
  step : St → V → List (St × List C)

namespace Monitor

variable {V C : Type} (m : Monitor V C)

/-- Remove duplicate candidate states (keeps the set of candidates small). -/
def dedup (l : List m.St) : List m.St :=
  l.foldl (fun acc s => if acc.any (m.beq s) then acc else acc ++ [s]) []

/-- One step for a set of candidates: successors that fail no enforced check. -/
def next (enf : C → Bool) (ss : List m.St) (v : V) : List m.St :=
  m.dedup (ss.flatMap fun s =>
    (m.step s v).filterMap fun (t, cs) => if cs.any enf then none else some t)

/-- Candidates after a whole run. -/
def after (enf : C → Bool) : List m.St → List V → List m.St
  | ss, [] => ss
  | ss, v :: vs => after enf (m.next enf ss v) vs

/-- The run passes the enforced checks: some candidate survives every view. -/
def accepts (enf : C → Bool) (tr : List V) : Bool :=
  !(m.after enf [m.init] tr).isEmpty

/-- For testing: the first view (0-based) where every candidate fails an
enforced check, and the enforced checks that failed there. -/
def firstFailure [BEq C] (enf : C → Bool) (tr : List V) : Option (Nat × List C) :=
  go 0 [m.init] tr
where
  go : Nat → List m.St → List V → Option (Nat × List C)
    | _, _, [] => none
    | k, ss, v :: vs =>
      let outs := ss.flatMap (m.step · v)
      let ok := outs.filterMap fun (t, cs) => if cs.any enf then none else some t
      if ok.isEmpty then
        some (k, (outs.flatMap (·.2)).filter enf |>.foldl (fun a c => if a.contains c then a else a ++ [c]) [])
      else go (k + 1) (m.dedup ok) vs

end Monitor

/-- A deterministic monitor step that fails the listed checks. -/
def det {S C : Type} (s : S) (cs : List C) : List (S × List C) := [(s, cs)]

/-- `fail k b`: the check `k` fails when `b` is false. -/
def fail {C : Type} (k : C) (b : Bool) : List C := if b then [] else [k]

/-- Property `k` of a monitored specification, for model `M` seen through `obs`:
every run from every start state that satisfies the environment assumptions
(`env`, itself a monitor whose checks all have to pass) passes the checks `enf`. -/
def Always (M : Hw.Model) {V C A : Type} (obs : M.State → M.Event → M.Input → V)
    (env : Monitor V A) (mon : Monitor V C) (enf : C → Bool) : Prop :=
  ∀ (s : M.State) (evs : List (M.Event × M.Input)),
    env.accepts (fun _ => true) (views M obs s evs) = true →
    mon.accepts enf (views M obs s evs) = true

/-- Non-interference: two runs from the same start state, with the same events,
whose inputs are related by `rel` at every event (equal except for a secret), both
in the environment and in `scope`, look the same through `look` at every event. -/
def NonInterference (M : Hw.Model) {V W A : Type} (obs : M.State → M.Event → M.Input → V)
    (env : Monitor V A) (rel : M.Input → M.Input → Prop) (scope : List V → Bool)
    (look : V → W) : Prop :=
  ∀ (s : M.State) (evs evs' : List (M.Event × M.Input)),
    evs.length = evs'.length →
    (∀ a b, (a, b) ∈ evs.zip evs' → a.1 = b.1 ∧ rel a.2 b.2) →
    env.accepts (fun _ => true) (views M obs s evs) = true →
    env.accepts (fun _ => true) (views M obs s evs') = true →
    scope (views M obs s evs) = true → scope (views M obs s evs') = true →
    (views M obs s evs).map look = (views M obs s evs').map look

/-- Reset purges history: two runs with the same events and inputs, from any two
start states that agree on `same` (for example the clock and reset levels), and
whose views satisfy `startsWithReset`, look the same through `look`. -/
def ResetPurges (M : Hw.Model) {V W A : Type} (obs : M.State → M.Event → M.Input → V)
    (env : Monitor V A) (same : M.State → M.State → Prop) (startsWithReset : List V → Bool)
    (look : List V → W) : Prop :=
  ∀ (s s' : M.State) (evs : List (M.Event × M.Input)), same s s' →
    startsWithReset (views M obs s evs) = true →
    env.accepts (fun _ => true) (views M obs s evs) = true →
    env.accepts (fun _ => true) (views M obs s' evs) = true →
    look (views M obs s evs) = look (views M obs s' evs)

/-- Cover (non-vacuity): some run in the environment reaches a view where `goal` holds. -/
def Reachable (M : Hw.Model) {V A : Type} (obs : M.State → M.Event → M.Input → V)
    (env : Monitor V A) (goal : List V → Bool) : Prop :=
  ∃ (s : M.State) (evs : List (M.Event × M.Input)),
    env.accepts (fun _ => true) (views M obs s evs) = true ∧ goal (views M obs s evs) = true

/-- AXI handshake rule (AMBA AXI, A3.2.1): a source that raised VALID keeps it high
until READY, and keeps the payload unchanged. `prev` and `cur` are
`(valid, ready, payload)` at two consecutive rising clock edges. -/
def holdUntilReady {P : Type} [BEq P] (prev cur : Bool × Bool × P) : Bool :=
  !(prev.1 && !prev.2.1) || (cur.1 && cur.2.2 == prev.2.2)

end Spec
