/-!
# `Hw.Cells`: Yosys's internal cell library, in Lean

One definition per cell of Yosys's simulation library `techlibs/common/simlib.v`
(combinational cells, then flip-flops and latches), transcribed from the copy
installed with Yosys 0.33 (`/usr/share/yosys/simlib.v`, SHA-256
`ff9ce5f8…d8707b9178`). Each definition cites the simlib line it copies.
Storage cells have extra conventions, given in their section below.

Conventions, so that generated code is a purely mechanical call:

* **Arguments** are the cell's parameters in simlib's declaration order, then its
  input ports in simlib's port order. Widths are explicit, so Lean checks that
  every connection has the width the cell's parameters say.
* `*_SIGNED` parameters are `Bool`; other parameters are `Nat`.
* A cell with one output returns it; a cell with several returns them as a tuple
  in simlib's port order.
* **`x`.** The model is two-valued: `x` means "some 0 or 1, unknown". Where
  simlib produces `x` for 0/1 inputs (division by zero, out-of-range part
  select, `$pmux` with several select bits set, `0 ** negative`), the cell takes
  one more argument `X_UNDEF`: a free value supplied by the generated model as
  an unconstrained input. No value is ever chosen here.
* **Verilog expression sizing.** `assign Y = A op B` evaluates `op` at the
  largest width involved and then truncates to `Y_WIDTH`. For `+ - * & | ^ ~`
  truncating first gives the same low bits, so operands are extended straight to
  `Y_WIDTH`. Division, modulo and right shifts do not commute with truncation,
  so they are computed at the full width first.

Cells simlib defines with 4-valued `x` semantics (`$eqx $nex $bweqx`),
tri-state (`$tribuf`), and cells the fixed elaboration flow never produces are
not here; the engine refuses them. See `CELLS.md` for the full classification.
-/

-- Every cell keeps all of simlib's parameters, even ones a cell ignores
-- (e.g. `B_SIGNED` on shifts, `A_SIGNED` on reductions), so that arguments match
-- simlib's interface exactly. Hence no unused-variable warnings here.
set_option linter.unusedVariables false

namespace Hw.Cells

/-! ## Helpers -/

/-- Extend (sign or zero) or truncate `a` to `w` bits, as Verilog does for an
operand of a context-determined expression. -/
@[inline] def ext (signed : Bool) (w : Nat) (a : BitVec n) : BitVec w :=
  if signed then a.signExtend w else a.setWidth w

/-- A 1-bit Verilog result (comparison, reduction, logic op) assigned to a wider
`Y`: zero-extended. -/
@[inline] def bool (Y_WIDTH : Nat) (b : Bool) : BitVec Y_WIDTH :=
  (BitVec.ofBool b).setWidth Y_WIDTH

/-- XOR of all bits (Verilog unary `^`). -/
def parity (a : BitVec n) : Bool :=
  (List.range n).foldl (fun acc i => acc ^^ a.getLsbD i) false

/-- `a ^ e` modulo `2^w`, by squaring over the bits of `e` (exact for any `e`). -/
def powBits (a : BitVec w) (e : BitVec m) : BitVec w :=
  ((List.range m).foldl
    (fun (acc : BitVec w × BitVec w) i =>
      (if e.getLsbD i then acc.1 * acc.2 else acc.1, acc.2 * acc.2))
    (1, a)).1

/-! ## Unary (simlib 42–114) -/

/-- simlib 42 `$not`: `Y = ~A` (`~$signed(A)` if `A_SIGNED`). -/
def not (A_SIGNED : Bool) (A_WIDTH Y_WIDTH : Nat) (A : BitVec A_WIDTH) : BitVec Y_WIDTH :=
  ~~~(ext A_SIGNED Y_WIDTH A)

/-- simlib 70 `$pos`: `Y = A` (`$signed(A)` if `A_SIGNED`). -/
def pos (A_SIGNED : Bool) (A_WIDTH Y_WIDTH : Nat) (A : BitVec A_WIDTH) : BitVec Y_WIDTH :=
  ext A_SIGNED Y_WIDTH A

/-- simlib 97 `$neg`: `Y = -A` (`-$signed(A)` if `A_SIGNED`). -/
def neg (A_SIGNED : Bool) (A_WIDTH Y_WIDTH : Nat) (A : BitVec A_WIDTH) : BitVec Y_WIDTH :=
  -(ext A_SIGNED Y_WIDTH A)

/-! ## Bitwise binary (simlib 124–234): signed only if both operands are -/

/-- simlib 124 `$and`: `Y = A & B`. -/
def and (A_SIGNED B_SIGNED : Bool) (A_WIDTH B_WIDTH Y_WIDTH : Nat)
    (A : BitVec A_WIDTH) (B : BitVec B_WIDTH) : BitVec Y_WIDTH :=
  let s := A_SIGNED && B_SIGNED
  ext s Y_WIDTH A &&& ext s Y_WIDTH B

/-- simlib 154 `$or`: `Y = A | B`. -/
def or (A_SIGNED B_SIGNED : Bool) (A_WIDTH B_WIDTH Y_WIDTH : Nat)
    (A : BitVec A_WIDTH) (B : BitVec B_WIDTH) : BitVec Y_WIDTH :=
  let s := A_SIGNED && B_SIGNED
  ext s Y_WIDTH A ||| ext s Y_WIDTH B

/-- simlib 184 `$xor`: `Y = A ^ B`. -/
def xor (A_SIGNED B_SIGNED : Bool) (A_WIDTH B_WIDTH Y_WIDTH : Nat)
    (A : BitVec A_WIDTH) (B : BitVec B_WIDTH) : BitVec Y_WIDTH :=
  let s := A_SIGNED && B_SIGNED
  ext s Y_WIDTH A ^^^ ext s Y_WIDTH B

/-- simlib 214 `$xnor`: `Y = A ~^ B`. -/
def xnor (A_SIGNED B_SIGNED : Bool) (A_WIDTH B_WIDTH Y_WIDTH : Nat)
    (A : BitVec A_WIDTH) (B : BitVec B_WIDTH) : BitVec Y_WIDTH :=
  let s := A_SIGNED && B_SIGNED
  ~~~(ext s Y_WIDTH A ^^^ ext s Y_WIDTH B)

/-! ## Reductions (simlib 244–370): 1-bit result, zero-extended -/

/-- simlib 244 `$reduce_and`: `Y = &A`. -/
def reduce_and (A_SIGNED : Bool) (A_WIDTH Y_WIDTH : Nat) (A : BitVec A_WIDTH) : BitVec Y_WIDTH :=
  bool Y_WIDTH (A == BitVec.allOnes A_WIDTH)

/-- simlib 271 `$reduce_or`: `Y = |A`. -/
def reduce_or (A_SIGNED : Bool) (A_WIDTH Y_WIDTH : Nat) (A : BitVec A_WIDTH) : BitVec Y_WIDTH :=
  bool Y_WIDTH (A != 0#A_WIDTH)

/-- simlib 298 `$reduce_xor`: `Y = ^A`. -/
def reduce_xor (A_SIGNED : Bool) (A_WIDTH Y_WIDTH : Nat) (A : BitVec A_WIDTH) : BitVec Y_WIDTH :=
  bool Y_WIDTH (parity A)

/-- simlib 325 `$reduce_xnor`: `Y = ~^A`. -/
def reduce_xnor (A_SIGNED : Bool) (A_WIDTH Y_WIDTH : Nat) (A : BitVec A_WIDTH) : BitVec Y_WIDTH :=
  bool Y_WIDTH (!parity A)

/-- simlib 353 `$reduce_bool`: `Y = !(!A)`. -/
def reduce_bool (A_SIGNED : Bool) (A_WIDTH Y_WIDTH : Nat) (A : BitVec A_WIDTH) : BitVec Y_WIDTH :=
  bool Y_WIDTH (A != 0#A_WIDTH)

/-! ## Shifts (simlib 374–523)

The shift amount `B` is always unsigned in Verilog (`B_SIGNED` has no effect on
`<< >> <<< >>>`). `A` is extended (sign-extended if `A_SIGNED`) to
`max A_WIDTH Y_WIDTH` before shifting, then the result is truncated. -/

/-- simlib 374 `$shl`: `Y = A << B`. -/
def shl (A_SIGNED B_SIGNED : Bool) (A_WIDTH B_WIDTH Y_WIDTH : Nat)
    (A : BitVec A_WIDTH) (B : BitVec B_WIDTH) : BitVec Y_WIDTH :=
  ((ext A_SIGNED (max A_WIDTH Y_WIDTH) A) <<< B).setWidth Y_WIDTH

/-- simlib 398 `$shr`: `Y = A >> B` (logical, after extending `A`). -/
def shr (A_SIGNED B_SIGNED : Bool) (A_WIDTH B_WIDTH Y_WIDTH : Nat)
    (A : BitVec A_WIDTH) (B : BitVec B_WIDTH) : BitVec Y_WIDTH :=
  ((ext A_SIGNED (max A_WIDTH Y_WIDTH) A) >>> B).setWidth Y_WIDTH

/-- simlib 422 `$sshl`: `Y = A <<< B` (same as `<<`). -/
def sshl (A_SIGNED B_SIGNED : Bool) (A_WIDTH B_WIDTH Y_WIDTH : Nat)
    (A : BitVec A_WIDTH) (B : BitVec B_WIDTH) : BitVec Y_WIDTH :=
  ((ext A_SIGNED (max A_WIDTH Y_WIDTH) A) <<< B).setWidth Y_WIDTH

/-- simlib 446 `$sshr`: `Y = A >>> B`: arithmetic if `A_SIGNED`, else logical. -/
def sshr (A_SIGNED B_SIGNED : Bool) (A_WIDTH B_WIDTH Y_WIDTH : Nat)
    (A : BitVec A_WIDTH) (B : BitVec B_WIDTH) : BitVec Y_WIDTH :=
  let a := ext A_SIGNED (max A_WIDTH Y_WIDTH) A
  (if A_SIGNED then a.sshiftRight' B else a >>> B).setWidth Y_WIDTH

/-- simlib 470 `$shift`: if `B_SIGNED` and `B < 0`, `Y = A << -B`; else `Y = A >> B`. -/
def shift (A_SIGNED B_SIGNED : Bool) (A_WIDTH B_WIDTH Y_WIDTH : Nat)
    (A : BitVec A_WIDTH) (B : BitVec B_WIDTH) : BitVec Y_WIDTH :=
  let a := ext A_SIGNED (max A_WIDTH Y_WIDTH) A
  (if B_SIGNED && B.msb then a <<< (-B) else a >>> B).setWidth Y_WIDTH

/-- simlib 502 `$shiftx`: `Y = A[B +: Y_WIDTH]` (`$signed(B)` if `B_SIGNED`).
Result bits whose index falls outside `A` are `x`: they take `X_UNDEF`'s bits. -/
def shiftx (A_SIGNED B_SIGNED : Bool) (A_WIDTH B_WIDTH Y_WIDTH : Nat)
    (A : BitVec A_WIDTH) (B : BitVec B_WIDTH) (X_UNDEF : BitVec Y_WIDTH) : BitVec Y_WIDTH :=
  let w := max A_WIDTH Y_WIDTH
  let a := A.setWidth w
  let inA := (BitVec.allOnes A_WIDTH).setWidth w
  let (data, valid) :=
    if B_SIGNED && B.msb then ((a <<< (-B)).setWidth Y_WIDTH, (inA <<< (-B)).setWidth Y_WIDTH)
    else ((a >>> B).setWidth Y_WIDTH, (inA >>> B).setWidth Y_WIDTH)
  (data &&& valid) ||| (X_UNDEF &&& ~~~valid)

/-! ## Arithmetic building blocks (simlib 527–638) -/

/-- simlib 527 `$fa`: full adder per bit. Returns `(X, Y)`: carry, sum.
(`^ (Y ^ Y)` in simlib only propagates `x`; it is 0 for 0/1 values.) -/
def fa (WIDTH : Nat) (A B C : BitVec WIDTH) : BitVec WIDTH × BitVec WIDTH :=
  let t1 := A ^^^ B
  ((A &&& B) ||| (C &&& t1), t1 ^^^ C)

/-- simlib 554 `$lcu`: `CO[0] = G[0] | P[0]&CI`, `CO[i] = G[i] | P[i]&CO[i-1]`. -/
def lcu (WIDTH : Nat) (P G : BitVec WIDTH) (CI : BitVec 1) : BitVec WIDTH :=
  ((List.range WIDTH).foldl
    (fun (acc : BitVec WIDTH × Bool) i =>
      let c := G.getLsbD i || (P.getLsbD i && acc.2)
      (if c then acc.1 ||| BitVec.twoPow WIDTH i else acc.1, c))
    (0#WIDTH, CI.getLsbD 0)).1

/-- simlib 589 `$alu`. Returns `(X, Y, CO)`: `X = AA ^ BB`, `Y = AA + BB + CI`,
`CO[i]` the carry out of bit `i`, where `AA`, `BB` are `A`, `B` extended to
`Y_WIDTH` (signed if both are) and `BB` is inverted when `BI`. The carry
vector is read off a `Y_WIDTH+1`-bit sum: the carry into bit `i` is
`sum ^ AA ^ BB` at bit `i`, so the carry out of bit `i` is that at bit `i+1`. -/
def alu (A_SIGNED B_SIGNED : Bool) (A_WIDTH B_WIDTH Y_WIDTH : Nat)
    (A : BitVec A_WIDTH) (B : BitVec B_WIDTH) (CI BI : BitVec 1) :
    BitVec Y_WIDTH × BitVec Y_WIDTH × BitVec Y_WIDTH :=
  let s := A_SIGNED && B_SIGNED
  let AA := ext s Y_WIDTH A
  let BB0 := ext s Y_WIDTH B
  let BB := if BI == 1#1 then ~~~BB0 else BB0
  let w1 := Y_WIDTH + 1
  let sum1 := AA.setWidth w1 + BB.setWidth w1 + CI.setWidth w1
  let cin := sum1 ^^^ AA.setWidth w1 ^^^ BB.setWidth w1
  (AA ^^^ BB, AA + BB + CI.setWidth Y_WIDTH, (cin >>> 1).setWidth Y_WIDTH)

/-! ## Comparisons (simlib 642–830): at `max A_WIDTH B_WIDTH`, 1-bit result -/

/-- Operands of a comparison, extended to the wider width (signed if both are). -/
@[inline] def cmpArgs (s : Bool) (A : BitVec A_WIDTH) (B : BitVec B_WIDTH) :
    BitVec (max A_WIDTH B_WIDTH) × BitVec (max A_WIDTH B_WIDTH) :=
  (ext s _ A, ext s _ B)

/-- simlib 642 `$lt`: `Y = A < B`. -/
def lt (A_SIGNED B_SIGNED : Bool) (A_WIDTH B_WIDTH Y_WIDTH : Nat)
    (A : BitVec A_WIDTH) (B : BitVec B_WIDTH) : BitVec Y_WIDTH :=
  let s := A_SIGNED && B_SIGNED
  let (a, b) := cmpArgs s A B
  bool Y_WIDTH (if s then a.slt b else a.ult b)

/-- simlib 666 `$le`: `Y = A <= B`. -/
def le (A_SIGNED B_SIGNED : Bool) (A_WIDTH B_WIDTH Y_WIDTH : Nat)
    (A : BitVec A_WIDTH) (B : BitVec B_WIDTH) : BitVec Y_WIDTH :=
  let s := A_SIGNED && B_SIGNED
  let (a, b) := cmpArgs s A B
  bool Y_WIDTH (if s then a.sle b else a.ule b)

/-- simlib 690 `$eq`: `Y = A == B`. -/
def eq (A_SIGNED B_SIGNED : Bool) (A_WIDTH B_WIDTH Y_WIDTH : Nat)
    (A : BitVec A_WIDTH) (B : BitVec B_WIDTH) : BitVec Y_WIDTH :=
  let (a, b) := cmpArgs (A_SIGNED && B_SIGNED) A B
  bool Y_WIDTH (a == b)

/-- simlib 714 `$ne`: `Y = A != B`. -/
def ne (A_SIGNED B_SIGNED : Bool) (A_WIDTH B_WIDTH Y_WIDTH : Nat)
    (A : BitVec A_WIDTH) (B : BitVec B_WIDTH) : BitVec Y_WIDTH :=
  let (a, b) := cmpArgs (A_SIGNED && B_SIGNED) A B
  bool Y_WIDTH (a != b)

/-- simlib 786 `$ge`: `Y = A >= B`. -/
def ge (A_SIGNED B_SIGNED : Bool) (A_WIDTH B_WIDTH Y_WIDTH : Nat)
    (A : BitVec A_WIDTH) (B : BitVec B_WIDTH) : BitVec Y_WIDTH :=
  let s := A_SIGNED && B_SIGNED
  let (a, b) := cmpArgs s A B
  bool Y_WIDTH (if s then b.sle a else b.ule a)

/-- simlib 810 `$gt`: `Y = A > B`. -/
def gt (A_SIGNED B_SIGNED : Bool) (A_WIDTH B_WIDTH Y_WIDTH : Nat)
    (A : BitVec A_WIDTH) (B : BitVec B_WIDTH) : BitVec Y_WIDTH :=
  let s := A_SIGNED && B_SIGNED
  let (a, b) := cmpArgs s A B
  bool Y_WIDTH (if s then b.slt a else b.ult a)

/-! ## Arithmetic (simlib 834–1172) -/

/-- simlib 834 `$add`: `Y = A + B`. -/
def add (A_SIGNED B_SIGNED : Bool) (A_WIDTH B_WIDTH Y_WIDTH : Nat)
    (A : BitVec A_WIDTH) (B : BitVec B_WIDTH) : BitVec Y_WIDTH :=
  let s := A_SIGNED && B_SIGNED
  ext s Y_WIDTH A + ext s Y_WIDTH B

/-- simlib 858 `$sub`: `Y = A - B`. -/
def sub (A_SIGNED B_SIGNED : Bool) (A_WIDTH B_WIDTH Y_WIDTH : Nat)
    (A : BitVec A_WIDTH) (B : BitVec B_WIDTH) : BitVec Y_WIDTH :=
  let s := A_SIGNED && B_SIGNED
  ext s Y_WIDTH A - ext s Y_WIDTH B

/-- simlib 882 `$mul`: `Y = A * B`. -/
def mul (A_SIGNED B_SIGNED : Bool) (A_WIDTH B_WIDTH Y_WIDTH : Nat)
    (A : BitVec A_WIDTH) (B : BitVec B_WIDTH) : BitVec Y_WIDTH :=
  let s := A_SIGNED && B_SIGNED
  ext s Y_WIDTH A * ext s Y_WIDTH B

/-- Width at which `/` and `%` are evaluated: `max A_WIDTH B_WIDTH Y_WIDTH`. -/
abbrev divWidth (A_WIDTH B_WIDTH Y_WIDTH : Nat) : Nat := max (max A_WIDTH B_WIDTH) Y_WIDTH

/-- simlib 1014 `$div`: `Y = A / B`, truncating toward 0; `x` when `B = 0`. -/
def div (A_SIGNED B_SIGNED : Bool) (A_WIDTH B_WIDTH Y_WIDTH : Nat)
    (A : BitVec A_WIDTH) (B : BitVec B_WIDTH) (X_UNDEF : BitVec Y_WIDTH) : BitVec Y_WIDTH :=
  let s := A_SIGNED && B_SIGNED
  let a := ext s (divWidth A_WIDTH B_WIDTH Y_WIDTH) A
  let b := ext s (divWidth A_WIDTH B_WIDTH Y_WIDTH) B
  if B == 0#B_WIDTH then X_UNDEF else (if s then a.sdiv b else a / b).setWidth Y_WIDTH

/-- simlib 1046 `$mod`: `Y = A % B`, sign of `A` (truncating); `x` when `B = 0`. -/
def mod (A_SIGNED B_SIGNED : Bool) (A_WIDTH B_WIDTH Y_WIDTH : Nat)
    (A : BitVec A_WIDTH) (B : BitVec B_WIDTH) (X_UNDEF : BitVec Y_WIDTH) : BitVec Y_WIDTH :=
  let s := A_SIGNED && B_SIGNED
  let a := ext s (divWidth A_WIDTH B_WIDTH Y_WIDTH) A
  let b := ext s (divWidth A_WIDTH B_WIDTH Y_WIDTH) B
  if B == 0#B_WIDTH then X_UNDEF else (if s then a.srem b else a % b).setWidth Y_WIDTH

/-- simlib 1076 `$divfloor`: division rounded toward −∞, transcribed literally
(signed case: buffers of `WIDTH+1` bits, `N_buf` adjusted when the signs
differ). Unsigned: `A / B`. `x` when `B = 0`. -/
def divfloor (A_SIGNED B_SIGNED : Bool) (A_WIDTH B_WIDTH Y_WIDTH : Nat)
    (A : BitVec A_WIDTH) (B : BitVec B_WIDTH) (X_UNDEF : BitVec Y_WIDTH) : BitVec Y_WIDTH :=
  if B == 0#B_WIDTH then X_UNDEF
  else if A_SIGNED && B_SIGNED then
    let w := divWidth A_WIDTH B_WIDTH Y_WIDTH + 1
    let A_buf := A.signExtend w
    let B_buf := B.signExtend w
    let N_buf := if A.msb == B.msb || A == 0#A_WIDTH then A_buf
                 else A_buf - (if B.msb then B_buf + 1 else B_buf - 1)
    (N_buf.sdiv B_buf).setWidth Y_WIDTH
  else
    let w := divWidth A_WIDTH B_WIDTH Y_WIDTH
    (A.setWidth w / B.setWidth w).setWidth Y_WIDTH

/-- simlib 1115 `$modfloor`: remainder of floored division, transcribed
literally (signed case: truncating remainder at `max B_WIDTH Y_WIDTH` bits, plus
`B` when the signs differ and it is nonzero). Unsigned: `A % B`. `x` when `B = 0`. -/
def modfloor (A_SIGNED B_SIGNED : Bool) (A_WIDTH B_WIDTH Y_WIDTH : Nat)
    (A : BitVec A_WIDTH) (B : BitVec B_WIDTH) (X_UNDEF : BitVec Y_WIDTH) : BitVec Y_WIDTH :=
  if B == 0#B_WIDTH then X_UNDEF
  else if A_SIGNED && B_SIGNED then
    let w := max B_WIDTH Y_WIDTH
    let B_buf := B.signExtend w
    let w2 := max (max A_WIDTH B_WIDTH) w
    let Y_trunc := ((A.signExtend w2).srem (B.signExtend w2)).setWidth w
    (if A.msb == B.msb || Y_trunc == 0#w then Y_trunc else B_buf + Y_trunc).setWidth Y_WIDTH
  else
    let w := divWidth A_WIDTH B_WIDTH Y_WIDTH
    (A.setWidth w % B.setWidth w).setWidth Y_WIDTH

/-- simlib 1148 `$pow`: `Y = A ** B`, only for equal signedness (`h`); the
mixed cases are refused because their Verilog typing has not been checked.
Evaluated at `max A_WIDTH Y_WIDTH` (`B` is self-determined). Signed with
negative `B`: `A = 1` gives 1, `A = -1` gives ±1 by the parity of `B`,
`A = 0` gives `x`, any other `A` gives 0. -/
def pow (A_SIGNED B_SIGNED : Bool) (A_WIDTH B_WIDTH Y_WIDTH : Nat)
    (A : BitVec A_WIDTH) (B : BitVec B_WIDTH) (X_UNDEF : BitVec Y_WIDTH)
    (_h : A_SIGNED = B_SIGNED) : BitVec Y_WIDTH :=
  let w := max A_WIDTH Y_WIDTH
  let a := ext A_SIGNED w A
  if A_SIGNED && B.msb then
    if a == 1#w then 1#Y_WIDTH
    else if a == BitVec.allOnes w then
      (if B.getLsbD 0 then BitVec.allOnes w else 1#w).setWidth Y_WIDTH
    else if a == 0#w then X_UNDEF
    else 0#Y_WIDTH
  else (powBits a B).setWidth Y_WIDTH

/-! ## Logic (simlib 1177–1242): 1-bit result, zero-extended -/

/-- simlib 1177 `$logic_not`: `Y = !A`. -/
def logic_not (A_SIGNED : Bool) (A_WIDTH Y_WIDTH : Nat) (A : BitVec A_WIDTH) : BitVec Y_WIDTH :=
  bool Y_WIDTH (A == 0#A_WIDTH)

/-- simlib 1198 `$logic_and`: `Y = A && B`. -/
def logic_and (A_SIGNED B_SIGNED : Bool) (A_WIDTH B_WIDTH Y_WIDTH : Nat)
    (A : BitVec A_WIDTH) (B : BitVec B_WIDTH) : BitVec Y_WIDTH :=
  bool Y_WIDTH (A != 0#A_WIDTH && B != 0#B_WIDTH)

/-- simlib 1222 `$logic_or`: `Y = A || B`. -/
def logic_or (A_SIGNED B_SIGNED : Bool) (A_WIDTH B_WIDTH Y_WIDTH : Nat)
    (A : BitVec A_WIDTH) (B : BitVec B_WIDTH) : BitVec Y_WIDTH :=
  bool Y_WIDTH (A != 0#A_WIDTH || B != 0#B_WIDTH)

/-! ## Wiring and selection (simlib 1246–1411, 1622) -/

/-- simlib 1246 `$slice`: `Y = A >> OFFSET` (bits past the top of `A` are 0). -/
def slice (OFFSET A_WIDTH Y_WIDTH : Nat) (A : BitVec A_WIDTH) : BitVec Y_WIDTH :=
  ((A.setWidth (max A_WIDTH Y_WIDTH)) >>> OFFSET).setWidth Y_WIDTH

/-- simlib 1261 `$concat`: `Y = {B, A}`. -/
def concat (A_WIDTH B_WIDTH : Nat) (A : BitVec A_WIDTH) (B : BitVec B_WIDTH) :
    BitVec (B_WIDTH + A_WIDTH) :=
  B ++ A

/-- simlib 1276 `$mux`: `Y = S ? B : A`. -/
def mux (WIDTH : Nat) (A B : BitVec WIDTH) (S : BitVec 1) : BitVec WIDTH :=
  if S == 1#1 then B else A

/-- simlib 1290 `$bmux`: `Y` is slice number `S` of `A` (`WIDTH` bits each). -/
def bmux (WIDTH S_WIDTH : Nat) (A : BitVec (WIDTH <<< S_WIDTH)) (S : BitVec S_WIDTH) :
    BitVec WIDTH :=
  A.extractLsb' (S.toNat * WIDTH) WIDTH

/-- simlib 1317 `$pmux`: `A` if no bit of `S` is set; slice `i` of `B` if only
bit `i` is; `x` if more than one is. (With exactly one bit set, `S = 2^i`, so
`i = log2 S`.) -/
def pmux (WIDTH S_WIDTH : Nat) (A : BitVec WIDTH) (B : BitVec (WIDTH * S_WIDTH))
    (S : BitVec S_WIDTH) (X_UNDEF : BitVec WIDTH) : BitVec WIDTH :=
  if S == 0#S_WIDTH then A
  else if (S &&& (S - 1#S_WIDTH)) == 0#S_WIDTH then B.extractLsb' (Nat.log2 S.toNat * WIDTH) WIDTH
  else X_UNDEF

/-- simlib 1351 `$demux`: slice `i` of `Y` is `A` when `S == i`, else 0. -/
def demux (WIDTH S_WIDTH : Nat) (A : BitVec WIDTH) (S : BitVec S_WIDTH) :
    BitVec (WIDTH <<< S_WIDTH) :=
  (A.setWidth (WIDTH <<< S_WIDTH)) <<< (S.toNat * WIDTH)

/-- simlib 1372 `$lut`: `Y = LUT[A]` (a `$bmux` over the low `2^WIDTH` bits of `LUT`). -/
def lut (WIDTH LUT : Nat) (A : BitVec WIDTH) : BitVec 1 :=
  BitVec.ofBool (LUT.testBit A.toNat)

/-- simlib 1387 `$sop`: sum of products. Term `i` matches unless, for some `j`,
`TABLE[2*WIDTH*i+2*j]` is set and `A[j]` is 1, or `TABLE[2*WIDTH*i+2*j+1]` is
set and `A[j]` is 0. `Y` is 1 if any of the `DEPTH` terms matches. -/
def sop (WIDTH DEPTH TABLE : Nat) (A : BitVec WIDTH) : BitVec 1 :=
  BitVec.ofBool <| (List.range DEPTH).any fun i => (List.range WIDTH).all fun j =>
    !(TABLE.testBit (2 * WIDTH * i + 2 * j) && A.getLsbD j) &&
    !(TABLE.testBit (2 * WIDTH * i + 2 * j + 1) && !A.getLsbD j)

/-- simlib 1622 `$bwmux`: per bit, `Y[i] = S[i] ? B[i] : A[i]`. -/
def bwmux (WIDTH : Nat) (A B S : BitVec WIDTH) : BitVec WIDTH :=
  (A &&& ~~~S) ||| (B &&& S)

/-! ## Formal (simlib 1728) -/

/-- simlib 1728 `$anyseq`: `Y = 'bx` on every evaluation, i.e. a free value. -/
def anyseq (WIDTH : Nat) (X_UNDEF : BitVec WIDTH) : BitVec WIDTH := X_UNDEF

/-! ## Flip-flops and latches (simlib 1823–2218)

simlib writes each storage cell as a Verilog `always` block. An edge-triggered
block `always @(posedge a, posedge b, ...)` runs when one of the listed signals
goes from 0 to 1, and then sets `Q` from the values its inputs have at that
moment. A latch is `always @*`: it runs whenever an input changes.

Each definition below gives the value of `Q` after one event:

* **Arguments:** the parameters in simlib's order, then the input ports in
  simlib's port order, then the current value of `Q`.
* **Edge ports.** A port named in the event list of an edge-triggered block
  (`CLK`, `ARST`, `ALOAD`, and the per-bit `SET`, `CLR` of `$dffsr`) is passed
  twice: `X_OLD`, its value just before the event, then `X`, its value after.
  If none of the listed signals rose, the block does not run and `Q` is
  returned unchanged.
* **Other inputs** are read at their value after the event, as Verilog does.
* `*_POLARITY` parameters are `Bool`. `ARST_VALUE` and `SRST_VALUE` are
  numbers, read as `WIDTH`-bit values.

Latches are transcribed here, but the engine places them only once its event
model handles combinational feedback. `$ff` (global clock, formal flows only)
is not here; see `CELLS.md`. -/

/-- simlib's `wire pos_x = X == X_POLARITY` for a 1-bit port. -/
@[inline] def active (POLARITY : Bool) (X : BitVec 1) : Bool := X == BitVec.ofBool POLARITY

/-- `posedge pos_x`: `pos_x` was 0 before the event and is 1 after it. -/
@[inline] def rose (POLARITY : Bool) (X_OLD X : BitVec 1) : Bool :=
  !active POLARITY X_OLD && active POLARITY X

/-- simlib's per-bit `pos_x = X_POLARITY ? X : ~X` (the multi-bit `SET`, `CLR`). -/
@[inline] def activeBits (POLARITY : Bool) (X : BitVec w) : BitVec w :=
  if POLARITY then X else ~~~X

/-- Per-bit `posedge pos_x[i]`. -/
@[inline] def roseBits (POLARITY : Bool) (X_OLD X : BitVec w) : BitVec w :=
  ~~~activeBits POLARITY X_OLD &&& activeBits POLARITY X

/-- simlib 1823 `$sr`: per bit, `always @*`: `CLR` active gives 0, else `SET`
active gives 1, else `Q` keeps its value. -/
def sr (WIDTH : Nat) (SET_POLARITY CLR_POLARITY : Bool) (SET CLR : BitVec WIDTH)
    (Q : BitVec WIDTH) : BitVec WIDTH :=
  let pos_set := activeBits SET_POLARITY SET
  let pos_clr := activeBits CLR_POLARITY CLR
  ~~~pos_clr &&& (pos_set ||| Q)

/-- simlib 1871 `$dff`: `always @(posedge pos_clk) Q <= D`. -/
def dff (WIDTH : Nat) (CLK_POLARITY : Bool) (CLK_OLD CLK : BitVec 1) (D : BitVec WIDTH)
    (Q : BitVec WIDTH) : BitVec WIDTH :=
  if rose CLK_POLARITY CLK_OLD CLK then D else Q

/-- simlib 1889 `$dffe`: `always @(posedge pos_clk) if (EN == EN_POLARITY) Q <= D`. -/
def dffe (WIDTH : Nat) (CLK_POLARITY EN_POLARITY : Bool) (CLK_OLD CLK : BitVec 1)
    (EN : BitVec 1) (D : BitVec WIDTH) (Q : BitVec WIDTH) : BitVec WIDTH :=
  if rose CLK_POLARITY CLK_OLD CLK then (if active EN_POLARITY EN then D else Q) else Q

/-- simlib 1909 `$dffsr`: per bit `i`,
`always @(posedge pos_set[i], posedge pos_clr[i], posedge pos_clk)`:
`CLR` active gives 0, else `SET` active gives 1, else `D`. -/
def dffsr (WIDTH : Nat) (CLK_POLARITY SET_POLARITY CLR_POLARITY : Bool)
    (CLK_OLD CLK : BitVec 1) (SET_OLD SET : BitVec WIDTH) (CLR_OLD CLR : BitVec WIDTH)
    (D : BitVec WIDTH) (Q : BitVec WIDTH) : BitVec WIDTH :=
  let pos_set := activeBits SET_POLARITY SET
  let pos_clr := activeBits CLR_POLARITY CLR
  let runs := roseBits SET_POLARITY SET_OLD SET ||| roseBits CLR_POLARITY CLR_OLD CLR |||
    (if rose CLK_POLARITY CLK_OLD CLK then BitVec.allOnes WIDTH else 0#WIDTH)
  let body := ~~~pos_clr &&& (pos_set ||| D)
  (runs &&& body) ||| (~~~runs &&& Q)

/-- simlib 1941 `$dffsre`: as `$dffsr`, but the last case is
`else if (EN == EN_POLARITY) Q[i] <= D[i]` (otherwise the bit keeps its value). -/
def dffsre (WIDTH : Nat) (CLK_POLARITY SET_POLARITY CLR_POLARITY EN_POLARITY : Bool)
    (CLK_OLD CLK : BitVec 1) (SET_OLD SET : BitVec WIDTH) (CLR_OLD CLR : BitVec WIDTH)
    (EN : BitVec 1) (D : BitVec WIDTH) (Q : BitVec WIDTH) : BitVec WIDTH :=
  let pos_set := activeBits SET_POLARITY SET
  let pos_clr := activeBits CLR_POLARITY CLR
  let runs := roseBits SET_POLARITY SET_OLD SET ||| roseBits CLR_POLARITY CLR_OLD CLR |||
    (if rose CLK_POLARITY CLK_OLD CLK then BitVec.allOnes WIDTH else 0#WIDTH)
  let body := ~~~pos_clr &&& (pos_set ||| (if active EN_POLARITY EN then D else Q))
  (runs &&& body) ||| (~~~runs &&& Q)

/-- simlib 1975 `$adff`: `always @(posedge pos_clk, posedge pos_arst)`:
`ARST` active gives `ARST_VALUE`, else `D`. -/
def adff (WIDTH : Nat) (CLK_POLARITY ARST_POLARITY : Bool) (ARST_VALUE : Nat)
    (CLK_OLD CLK : BitVec 1) (ARST_OLD ARST : BitVec 1) (D : BitVec WIDTH)
    (Q : BitVec WIDTH) : BitVec WIDTH :=
  if rose CLK_POLARITY CLK_OLD CLK || rose ARST_POLARITY ARST_OLD ARST then
    (if active ARST_POLARITY ARST then BitVec.ofNat WIDTH ARST_VALUE else D)
  else Q

/-- simlib 1999 `$aldff`: `always @(posedge pos_clk, posedge pos_aload)`:
`ALOAD` active gives `AD`, else `D`. -/
def aldff (WIDTH : Nat) (CLK_POLARITY ALOAD_POLARITY : Bool)
    (CLK_OLD CLK : BitVec 1) (ALOAD_OLD ALOAD : BitVec 1) (AD D : BitVec WIDTH)
    (Q : BitVec WIDTH) : BitVec WIDTH :=
  if rose CLK_POLARITY CLK_OLD CLK || rose ALOAD_POLARITY ALOAD_OLD ALOAD then
    (if active ALOAD_POLARITY ALOAD then AD else D)
  else Q

/-- simlib 2023 `$sdff`: `always @(posedge pos_clk)`: `SRST` active gives
`SRST_VALUE`, else `D`. -/
def sdff (WIDTH : Nat) (CLK_POLARITY SRST_POLARITY : Bool) (SRST_VALUE : Nat)
    (CLK_OLD CLK : BitVec 1) (SRST : BitVec 1) (D : BitVec WIDTH)
    (Q : BitVec WIDTH) : BitVec WIDTH :=
  if rose CLK_POLARITY CLK_OLD CLK then
    (if active SRST_POLARITY SRST then BitVec.ofNat WIDTH SRST_VALUE else D)
  else Q

/-- simlib 2047 `$adffe`: as `$adff`, but `D` is loaded only if `EN == EN_POLARITY`. -/
def adffe (WIDTH : Nat) (CLK_POLARITY EN_POLARITY ARST_POLARITY : Bool) (ARST_VALUE : Nat)
    (CLK_OLD CLK : BitVec 1) (ARST_OLD ARST : BitVec 1) (EN : BitVec 1) (D : BitVec WIDTH)
    (Q : BitVec WIDTH) : BitVec WIDTH :=
  if rose CLK_POLARITY CLK_OLD CLK || rose ARST_POLARITY ARST_OLD ARST then
    (if active ARST_POLARITY ARST then BitVec.ofNat WIDTH ARST_VALUE
     else if active EN_POLARITY EN then D else Q)
  else Q

/-- simlib 2072 `$aldffe`: as `$aldff`, but `D` is loaded only if `EN == EN_POLARITY`. -/
def aldffe (WIDTH : Nat) (CLK_POLARITY EN_POLARITY ALOAD_POLARITY : Bool)
    (CLK_OLD CLK : BitVec 1) (ALOAD_OLD ALOAD : BitVec 1) (AD : BitVec WIDTH) (EN : BitVec 1)
    (D : BitVec WIDTH) (Q : BitVec WIDTH) : BitVec WIDTH :=
  if rose CLK_POLARITY CLK_OLD CLK || rose ALOAD_POLARITY ALOAD_OLD ALOAD then
    (if active ALOAD_POLARITY ALOAD then AD else if active EN_POLARITY EN then D else Q)
  else Q

/-- simlib 2097 `$sdffe`: as `$sdff`; `SRST` wins over `EN`, and `D` is loaded only
if `EN == EN_POLARITY`. -/
def sdffe (WIDTH : Nat) (CLK_POLARITY EN_POLARITY SRST_POLARITY : Bool) (SRST_VALUE : Nat)
    (CLK_OLD CLK : BitVec 1) (SRST EN : BitVec 1) (D : BitVec WIDTH)
    (Q : BitVec WIDTH) : BitVec WIDTH :=
  if rose CLK_POLARITY CLK_OLD CLK then
    (if active SRST_POLARITY SRST then BitVec.ofNat WIDTH SRST_VALUE
     else if active EN_POLARITY EN then D else Q)
  else Q

/-- simlib 2122 `$sdffce`: as `$sdffe`, but `EN` gates the reset too: nothing
happens unless `EN == EN_POLARITY`. -/
def sdffce (WIDTH : Nat) (CLK_POLARITY EN_POLARITY SRST_POLARITY : Bool) (SRST_VALUE : Nat)
    (CLK_OLD CLK : BitVec 1) (SRST EN : BitVec 1) (D : BitVec WIDTH)
    (Q : BitVec WIDTH) : BitVec WIDTH :=
  if rose CLK_POLARITY CLK_OLD CLK then
    (if active EN_POLARITY EN then
      (if active SRST_POLARITY SRST then BitVec.ofNat WIDTH SRST_VALUE else D)
     else Q)
  else Q

/-- simlib 2149 `$dlatch`: `always @*`: `EN == EN_POLARITY` gives `D`, else `Q`
keeps its value. -/
def dlatch (WIDTH : Nat) (EN_POLARITY : Bool) (EN : BitVec 1) (D : BitVec WIDTH)
    (Q : BitVec WIDTH) : BitVec WIDTH :=
  if active EN_POLARITY EN then D else Q

/-- simlib 2167 `$adlatch`: `always @*`: `ARST` active gives `ARST_VALUE`, else
`EN` active gives `D`, else `Q` keeps its value. -/
def adlatch (WIDTH : Nat) (EN_POLARITY ARST_POLARITY : Bool) (ARST_VALUE : Nat)
    (EN ARST : BitVec 1) (D : BitVec WIDTH) (Q : BitVec WIDTH) : BitVec WIDTH :=
  if active ARST_POLARITY ARST then BitVec.ofNat WIDTH ARST_VALUE
  else if active EN_POLARITY EN then D else Q

/-- simlib 2190 `$dlatchsr`: per bit, `always @*`: `CLR` active gives 0, else
`SET` active gives 1, else `EN` active gives `D`, else the bit keeps its value. -/
def dlatchsr (WIDTH : Nat) (EN_POLARITY SET_POLARITY CLR_POLARITY : Bool) (EN : BitVec 1)
    (SET CLR : BitVec WIDTH) (D : BitVec WIDTH) (Q : BitVec WIDTH) : BitVec WIDTH :=
  let pos_set := activeBits SET_POLARITY SET
  let pos_clr := activeBits CLR_POLARITY CLR
  ~~~pos_clr &&& (pos_set ||| (if active EN_POLARITY EN then D else Q))

end Hw.Cells
