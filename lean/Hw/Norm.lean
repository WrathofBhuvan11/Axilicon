import Lean

/-!
# `Hw.reduceMaxNat`: evaluate `max` on literal widths

Cell definitions size intermediate values with `max A_WIDTH Y_WIDTH` (simlib's
rule). Once the widths are literals, `bv_decide` still sees `BitVec (max 4 1)`
and treats such terms as opaque. This `dsimproc` replaces `max a b` on two
numerals with its value. It is definitional, so it can rewrite widths inside types.
Use it in the `simp` call before `bv_decide`.
-/

open Lean Meta Simp

namespace Hw

dsimproc reduceMaxNat ((max _ _ : Nat)) := fun e => do
  let_expr Max.max _ _ a b ← e | return .continue
  let some x ← Nat.fromExpr? a | return .continue
  let some y ← Nat.fromExpr? b | return .continue
  return .done <| toExpr (max x y)

end Hw
