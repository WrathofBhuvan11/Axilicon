import Lean.Meta.Tactic.Simp.RegisterCommand

/-!
# `hw_unfold`

Simp set holding every generated cell definition, so a proof can unfold whatever cells
a netlist uses without naming them.
-/
register_simp_attr hw_unfold
