import Spec.Trace

/-!
# `Spec.Lift`: from one event to every run

The one proof principle behind every monitored property. Pick a relation `J`
between the monitor's state and the model's state. If, from related states, every
event of the model has a monitor successor that fails no enforced check and is
related to the model's next state, and if the monitor's initial state is related to
every model state, then every run passes (`Spec.Always`).

* A *local* property (one that follows from a single event of the model, from any
  state) takes `J` true everywhere.
* A scoreboard property takes as `J` the invariant that ties the scoreboard to the
  model's registers; finding that invariant is the proof's real work.

The environment assumptions are not used here; properties that need them take
them into `J` through a lemma of their own.
-/

namespace Spec
namespace Monitor

variable {V C : Type} (m : Monitor V C)

theorem mem_foldl_dedup (hbeq : ∀ a b, m.beq a b = true → a = b) :
    ∀ (l acc : List m.St) (a : m.St), (a ∈ acc ∨ a ∈ l) →
      a ∈ l.foldl (fun acc s => if acc.any (m.beq s) then acc else acc ++ [s]) acc := by
  intro l
  induction l with
  | nil => intro acc a h; simpa using h
  | cons x t ih =>
    intro acc a h
    simp only [List.foldl]
    apply ih
    by_cases hx : acc.any (m.beq x) = true
    · rw [if_pos hx]
      rcases h with h | h
      · exact Or.inl h
      · rcases List.mem_cons.mp h with h1 | h1
        · subst h1
          obtain ⟨y, hy, hxy⟩ := List.any_eq_true.mp hx
          rw [hbeq _ _ hxy]
          exact Or.inl hy
        · exact Or.inr h1
    · rw [if_neg hx]
      rcases h with h | h
      · exact Or.inl (List.mem_append_left _ h)
      · rcases List.mem_cons.mp h with h1 | h1
        · subst h1
          exact Or.inl (List.mem_append_right _ (List.mem_singleton_self _))
        · exact Or.inr h1

theorem mem_dedup (hbeq : ∀ a b, m.beq a b = true → a = b) (l : List m.St) (a : m.St)
    (h : a ∈ l) : a ∈ m.dedup l :=
  m.mem_foldl_dedup hbeq l [] a (Or.inr h)

theorem mem_next (hbeq : ∀ a b, m.beq a b = true → a = b) (enf : C → Bool)
    (ss : List m.St) (v : V) (st : m.St) (hst : st ∈ ss) (t : m.St) (cs : List C)
    (hp : (t, cs) ∈ m.step st v) (hcs : cs.any enf = false) : t ∈ m.next enf ss v := by
  unfold Monitor.next
  apply m.mem_dedup hbeq
  rw [List.mem_flatMap]
  refine ⟨st, hst, ?_⟩
  rw [List.mem_filterMap]
  exact ⟨(t, cs), hp, by simp [hcs]⟩

/-- Candidates survive a whole run when a related successor exists at every event. -/
theorem after_inv (hbeq : ∀ a b, m.beq a b = true → a = b) (enf : C → Bool)
    (M : Hw.Model) (obs : M.State → M.Event → M.Input → V) (J : m.St → M.State → Prop)
    (hstep : ∀ st s e i, J st s →
      ∃ t cs, (t, cs) ∈ m.step st (obs s e i) ∧ cs.any enf = false ∧ J t (M.step s e i)) :
    ∀ (evs : List (M.Event × M.Input)) (s : M.State) (ss : List m.St) (st : m.St),
      st ∈ ss → J st s → ∃ t, t ∈ m.after enf ss (views M obs s evs) := by
  intro evs
  induction evs with
  | nil => intro s ss st h _; exact ⟨st, by simpa [views, Monitor.after] using h⟩
  | cons p rest ih =>
    intro s ss st h hJ
    obtain ⟨e, i⟩ := p
    obtain ⟨t, cs, hp, hcs, hJ'⟩ := hstep st s e i hJ
    simp only [views, Monitor.after]
    exact ih (M.step s e i) _ t (m.mem_next hbeq enf ss _ st h t cs hp hcs) hJ'

end Monitor

/-! Rewriting a monitor step's failure list. -/

@[simp] theorem any_fail {C : Type} (k : C) (b : Bool) (p : C → Bool) :
    (fail k b).any p = (!b && p k) := by
  cases b <;> simp [fail]

@[simp] theorem any_ite {α : Type} {c : Prop} [Decidable c] (a b : List α) (p : α → Bool) :
    (if c then a else b).any p = if c then a.any p else b.any p := by
  split <;> rfl

@[simp] theorem mem_det {S C : Type} (s t : S) (cs ds : List C) :
    (t, ds) ∈ det s cs ↔ t = s ∧ ds = cs := by
  simp [det]

/-- The proof principle (see the module header). -/
theorem always_of_inv {V C A : Type} (M : Hw.Model) (obs : M.State → M.Event → M.Input → V)
    (env : Monitor V A) (mon : Monitor V C) (enf : C → Bool)
    (hbeq : ∀ a b, mon.beq a b = true → a = b) (J : mon.St → M.State → Prop)
    (hinit : ∀ s, J mon.init s)
    (hstep : ∀ st s e i, J st s →
      ∃ t cs, (t, cs) ∈ mon.step st (obs s e i) ∧ cs.any enf = false ∧ J t (M.step s e i)) :
    Always M obs env mon enf := by
  intro s evs _
  obtain ⟨t, ht⟩ := mon.after_inv hbeq enf M obs J hstep evs s [mon.init] mon.init (by simp) (hinit s)
  unfold Monitor.accepts
  cases hx : mon.after enf [mon.init] (views M obs s evs) with
  | nil => rw [hx] at ht; simp at ht
  | cons _ _ => rfl

/-- A local property: every monitor step on a view the model can produce has a
successor that fails no enforced check. -/
theorem always_of_local {V C A : Type} (M : Hw.Model) (obs : M.State → M.Event → M.Input → V)
    (env : Monitor V A) (mon : Monitor V C) (enf : C → Bool)
    (hbeq : ∀ a b, mon.beq a b = true → a = b)
    (hstep : ∀ st s e i, ∃ t cs, (t, cs) ∈ mon.step st (obs s e i) ∧ cs.any enf = false) :
    Always M obs env mon enf :=
  always_of_inv M obs env mon enf hbeq (fun _ _ => True) (fun _ => trivial)
    (fun st s e i _ => by
      obtain ⟨t, cs, h1, h2⟩ := hstep st s e i
      exact ⟨t, cs, h1, h2, trivial⟩)

/-! ## Invariants that use the environment assumptions

Some invariants hold only on runs the environment accepts (for example, a
synchronizer is clean only once its clock has ticked during reset). Then `J` also
relates the environment monitor's state, and the step only has to be shown for
environment steps that fail no assumption. -/

namespace Monitor

variable {V C : Type} (m : Monitor V C)

theorem mem_of_mem_foldl_dedup :
    ∀ (l acc : List m.St) (a : m.St),
      a ∈ l.foldl (fun acc s => if acc.any (m.beq s) then acc else acc ++ [s]) acc → a ∈ acc ∨ a ∈ l := by
  intro l
  induction l with
  | nil => intro acc a h; exact Or.inl (by simpa using h)
  | cons x t ih =>
    intro acc a h
    simp only [List.foldl] at h
    rcases ih _ a h with h1 | h1
    · split at h1
      · exact Or.inl h1
      · rcases List.mem_append.mp h1 with h2 | h2
        · exact Or.inl h2
        · exact Or.inr (List.mem_cons.mpr (Or.inl (List.mem_singleton.mp h2)))
    · exact Or.inr (List.mem_cons_of_mem _ h1)

theorem mem_of_mem_dedup (l : List m.St) (a : m.St) (h : a ∈ m.dedup l) : a ∈ l := by
  rcases m.mem_of_mem_foldl_dedup l [] a h with h1 | h1
  · simp at h1
  · exact h1

/-- A candidate after one step comes from some candidate before it, by a step that
fails no enforced check. -/
theorem of_mem_next (enf : C → Bool) (ss : List m.St) (v : V) (t : m.St) (h : t ∈ m.next enf ss v) :
    ∃ st ∈ ss, ∃ cs, (t, cs) ∈ m.step st v ∧ cs.any enf = false := by
  unfold Monitor.next at h
  have h1 := m.mem_of_mem_dedup _ t h
  rw [List.mem_flatMap] at h1
  obtain ⟨st, hst, h2⟩ := h1
  rw [List.mem_filterMap] at h2
  obtain ⟨⟨t', cs⟩, hp, h3⟩ := h2
  by_cases hc : cs.any enf = true
  · simp [hc] at h3
  · simp only [hc] at h3
    simp at h3
    subst h3
    exact ⟨st, hst, cs, hp, by simpa using hc⟩

theorem after_nil (enf : C → Bool) : ∀ (tr : List V), m.after enf [] tr = [] := by
  intro tr
  induction tr with
  | nil => rfl
  | cons v vs ih =>
    simp only [Monitor.after, Monitor.next, List.flatMap_nil]
    exact ih

end Monitor

/-- `always_of_inv` with the environment monitor's state in the invariant: from related
states, every event that the environment accepts (its step fails no assumption) has a
monitor successor that fails no enforced check and is related again. -/
theorem always_of_inv_env {V C A : Type} (M : Hw.Model) (obs : M.State → M.Event → M.Input → V)
    (env : Monitor V A) (mon : Monitor V C) (enf : C → Bool)
    (hbeq : ∀ a b, mon.beq a b = true → a = b) (J : env.St → mon.St → M.State → Prop)
    (hinit : ∀ s, J env.init mon.init s)
    (hstep : ∀ es st s e i, J es st s → ∀ es', (es', ([] : List A)) ∈ env.step es (obs s e i) →
      ∃ t cs, (t, cs) ∈ mon.step st (obs s e i) ∧ cs.any enf = false ∧ J es' t (M.step s e i)) :
    Always M obs env mon enf := by
  have key : ∀ (evs : List (M.Event × M.Input)) (s : M.State) (ES : List env.St) (ss : List mon.St),
      (∀ es ∈ ES, ∃ st ∈ ss, J es st s) →
      env.after (fun _ => true) ES (views M obs s evs) ≠ [] →
      mon.after enf ss (views M obs s evs) ≠ [] := by
    intro evs
    induction evs with
    | nil =>
      intro s ES ss hJ hE
      simp only [views, Monitor.after] at hE ⊢
      obtain ⟨es, hes⟩ := List.exists_mem_of_ne_nil ES hE
      obtain ⟨st, hst, _⟩ := hJ es hes
      exact List.ne_nil_of_mem hst
    | cons p rest ih =>
      intro s ES ss hJ hE
      obtain ⟨e, i⟩ := p
      simp only [views, Monitor.after] at hE ⊢
      apply ih (M.step s e i) _ _ _ hE
      intro es' hes'
      obtain ⟨es, hes, cs, hp, hcs⟩ := env.of_mem_next (fun _ => true) ES _ es' hes'
      have hcs0 : cs = [] := by
        cases cs with
        | nil => rfl
        | cons c cs => simp at hcs
      subst hcs0
      obtain ⟨st, hst, hJ1⟩ := hJ es hes
      obtain ⟨t, cs', hp', hcs', hJ'⟩ := hstep es st s e i hJ1 es' hp
      exact ⟨t, mon.mem_next hbeq enf ss _ st hst t cs' hp' hcs', hJ'⟩
  intro s evs hacc
  unfold Monitor.accepts at hacc ⊢
  have h := key evs s [env.init] [mon.init] (by
    intro es hes
    simp at hes
    subst hes
    exact ⟨mon.init, by simp, hinit s⟩) (by
      intro h0
      simp [h0] at hacc)
  cases hx : mon.after enf [mon.init] (views M obs s evs) with
  | nil => exact absurd hx h
  | cons _ _ => rfl

end Spec
