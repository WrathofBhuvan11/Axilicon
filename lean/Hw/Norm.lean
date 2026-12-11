import Lean

/-!
# `Hw.reduceMaxNat`

Rewrites `max a b` on numerals to its value, including inside types, so
`BitVec (max 4 1)` becomes `BitVec 4` for `bv_decide`. Use it in the `simp` before
`bv_decide`.
-/

open Lean Meta Simp

namespace Hw

dsimproc reduceMaxNat ((max _ _ : Nat)) := fun e => do
  let_expr Max.max _ _ a b ← e | return .continue
  let some x ← Nat.fromExpr? a | return .continue
  let some y ← Nat.fromExpr? b | return .continue
  return .done <| toExpr (max x y)

end Hw
