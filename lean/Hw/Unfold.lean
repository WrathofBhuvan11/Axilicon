import Lean.Meta.Tactic.Simp.RegisterCommand

/-!
# `hw_unfold`: the simp set of generated cell definitions

Every definition `scripts/gen_liberty.py` generates carries `@[hw_unfold]`, so a proof
can unfold whichever library cells a netlist happens to use (`simp only [hw_unfold]`)
without naming them: each synthesis run picks different cells.
-/
register_simp_attr hw_unfold
