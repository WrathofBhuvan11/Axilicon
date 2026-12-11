import Hw.Cells

/-!
# `Hw.BV4`: four-valued bit vectors (0, 1, X, Z) and Yosys cells over them

The hardware model (`Hw.Cells`, `BitVec`) is two-valued: an undefined bit is a
free 0-or-1 input. Verilog *simulation* has two more values, X (unknown) and Z
(high impedance). This file is the second, simulation-level view:

* `BV4 n` stores a vector as two `BitVec`s, the encoding Verilog simulators use
  (VPI aval/bval): bit `i` is 0 = (0,0), 1 = (1,0), Z = (0,1), X = (1,1) in
  (`val`, `unk`). Being two `BitVec`s, it keeps `bv_decide`.
* `BitVec` is the X/Z-free special case: `↑b` (coercion) embeds it,
  `BV4.Known` is the subtype with no X/Z, and `toBitVec?` comes back down,
  returning `none` when an X or Z is present (no value is ever picked).
* `Refines b v`: the 0/1 vector `b` is one of the vectors `v` may stand for
  (equal on every known bit). It links the two models.
* `Hw.Cells4.<cell>`: the cell's simlib definition evaluated with Verilog's
  four-valued operators, same arguments as `Hw.Cells.<cell>` (no `X_UNDEF`:
  here X is a value). Includes `$eqx $nex $bweqx $tribuf`, which the
  two-valued model refuses.
-/

set_option linter.unusedVariables false

namespace Hw

structure BV4 (n : Nat) where
  val : BitVec n
  unk : BitVec n
  deriving DecidableEq, Repr, Inhabited

namespace BV4

/-- A 0/1 vector is a four-valued vector with no X or Z. -/
def ofBitVec (v : BitVec n) : BV4 n := ⟨v, 0⟩
instance : Coe (BitVec n) (BV4 n) := ⟨ofBitVec⟩

def allX (n : Nat) : BV4 n := ⟨BitVec.allOnes n, BitVec.allOnes n⟩
def allZ (n : Nat) : BV4 n := ⟨0, BitVec.allOnes n⟩

/-- The four-valued vectors with no X or Z: exactly the `BitVec`s. -/
def Known (n : Nat) := { v : BV4 n // v.unk = 0 }

/-- Back to two values, only when no bit is X or Z. -/
def toBitVec? (v : BV4 n) : Option (BitVec n) := if v.unk = 0 then some v.val else none

/-- `b` is one of the 0/1 vectors `v` may stand for: equal on every known bit. -/
def Refines (b : BitVec n) (v : BV4 n) : Prop := (b ^^^ v.val) &&& ~~~v.unk = 0

/-- Bits known to be 1, and known to be 0. -/
def ones (v : BV4 n) : BitVec n := v.val &&& ~~~v.unk
def zeros (v : BV4 n) : BitVec n := ~~~v.val &&& ~~~v.unk

/-- The vector with the given known-1 and known-0 bits; every other bit is X. -/
def mk01 (o z : BitVec n) : BV4 n := ⟨o ||| ~~~(o ||| z), ~~~(o ||| z)⟩

/-- Extend (sign or zero) or truncate, as for a Verilog operand: X and Z are
copied by sign extension, new zero-extended bits are known 0. -/
def ext (signed : Bool) (w : Nat) (v : BV4 n) : BV4 w :=
  ⟨Hw.Cells.ext signed w v.val, Hw.Cells.ext signed w v.unk⟩

/-- Verilog `c ? b : a` with `c` X or Z: per bit, the common value where `a` and `b`
are identical (0 with 0, 1 with 1, Z with Z), else X. -/
def combine (a b : BV4 n) : BV4 n :=
  let same := ~~~((a.val ^^^ b.val) ||| (a.unk ^^^ b.unk))
  ⟨(a.val &&& same) ||| ~~~same, (a.unk &&& same) ||| ~~~same⟩

def t1 : BV4 1 := ⟨1#1, 0#1⟩
def f1 : BV4 1 := ⟨0#1, 0#1⟩
def x1 : BV4 1 := ⟨1#1, 1#1⟩
def ofBool (b : Bool) : BV4 1 := if b then t1 else f1

/-- A 1-bit result assigned to a wider `Y`: zero-extended. -/
def bool (w : Nat) (r : BV4 1) : BV4 w := ⟨r.val.setWidth w, r.unk.setWidth w⟩

/-- Verilog truth value of a vector (`|A`): 1 if a bit is known 1, 0 if all are known 0, else X. -/
def truth (v : BV4 n) : BV4 1 :=
  if v.ones ≠ 0 then t1 else if v.unk = 0 then f1 else x1

def not1 (r : BV4 1) : BV4 1 := mk01 r.zeros r.ones
def and1 (a b : BV4 1) : BV4 1 := mk01 (a.ones &&& b.ones) (a.zeros ||| b.zeros)
def or1 (a b : BV4 1) : BV4 1 := mk01 (a.ones ||| b.ones) (a.zeros &&& b.zeros)

end BV4

namespace Cells4
open BV4

/-! ## Unary -/

/-- simlib 42 `$not`: `~A`; `~X = ~Z = X`. -/
def not (A_SIGNED : Bool) (A_WIDTH Y_WIDTH : Nat) (A : BV4 A_WIDTH) : BV4 Y_WIDTH :=
  let a := ext A_SIGNED Y_WIDTH A
  mk01 a.zeros a.ones

/-- simlib 70 `$pos`: `A`, extended; X and Z are copied. -/
def pos (A_SIGNED : Bool) (A_WIDTH Y_WIDTH : Nat) (A : BV4 A_WIDTH) : BV4 Y_WIDTH :=
  ext A_SIGNED Y_WIDTH A

/-- simlib 97 `$neg`: arithmetic, so any X/Z bit makes every result bit X. -/
def neg (A_SIGNED : Bool) (A_WIDTH Y_WIDTH : Nat) (A : BV4 A_WIDTH) : BV4 Y_WIDTH :=
  if A.unk ≠ 0 then allX Y_WIDTH else ↑(Hw.Cells.neg A_SIGNED A_WIDTH Y_WIDTH A.val)

/-! ## Bitwise -/

/-- simlib 124 `$and`: 0 wins; 1 & 1 = 1; otherwise X. -/
def and (A_SIGNED B_SIGNED : Bool) (A_WIDTH B_WIDTH Y_WIDTH : Nat)
    (A : BV4 A_WIDTH) (B : BV4 B_WIDTH) : BV4 Y_WIDTH :=
  let s := A_SIGNED && B_SIGNED
  let a := ext s Y_WIDTH A; let b := ext s Y_WIDTH B
  mk01 (a.ones &&& b.ones) (a.zeros ||| b.zeros)

/-- simlib 154 `$or`: 1 wins; 0 | 0 = 0; otherwise X. -/
def or (A_SIGNED B_SIGNED : Bool) (A_WIDTH B_WIDTH Y_WIDTH : Nat)
    (A : BV4 A_WIDTH) (B : BV4 B_WIDTH) : BV4 Y_WIDTH :=
  let s := A_SIGNED && B_SIGNED
  let a := ext s Y_WIDTH A; let b := ext s Y_WIDTH B
  mk01 (a.ones ||| b.ones) (a.zeros &&& b.zeros)

/-- simlib 184 `$xor`: X wherever either bit is X or Z. -/
def xor (A_SIGNED B_SIGNED : Bool) (A_WIDTH B_WIDTH Y_WIDTH : Nat)
    (A : BV4 A_WIDTH) (B : BV4 B_WIDTH) : BV4 Y_WIDTH :=
  let s := A_SIGNED && B_SIGNED
  let a := ext s Y_WIDTH A; let b := ext s Y_WIDTH B
  let k := ~~~(a.unk ||| b.unk)
  let r := a.val ^^^ b.val
  mk01 (r &&& k) (~~~r &&& k)

/-- simlib 214 `$xnor`. -/
def xnor (A_SIGNED B_SIGNED : Bool) (A_WIDTH B_WIDTH Y_WIDTH : Nat)
    (A : BV4 A_WIDTH) (B : BV4 B_WIDTH) : BV4 Y_WIDTH :=
  let s := A_SIGNED && B_SIGNED
  let a := ext s Y_WIDTH A; let b := ext s Y_WIDTH B
  let k := ~~~(a.unk ||| b.unk)
  let r := ~~~(a.val ^^^ b.val)
  mk01 (r &&& k) (~~~r &&& k)

/-! ## Reductions and logic: 1-bit result, zero-extended -/

/-- simlib 244 `$reduce_and`: 0 if a bit is known 0; 1 if all are known 1; else X. -/
def reduce_and (A_SIGNED : Bool) (A_WIDTH Y_WIDTH : Nat) (A : BV4 A_WIDTH) : BV4 Y_WIDTH :=
  bool Y_WIDTH (if A.zeros ≠ 0 then f1 else if A.unk = 0 then t1 else x1)

/-- simlib 271 `$reduce_or`. -/
def reduce_or (A_SIGNED : Bool) (A_WIDTH Y_WIDTH : Nat) (A : BV4 A_WIDTH) : BV4 Y_WIDTH :=
  bool Y_WIDTH (truth A)

/-- simlib 298 `$reduce_xor`: X if any bit is X or Z. -/
def reduce_xor (A_SIGNED : Bool) (A_WIDTH Y_WIDTH : Nat) (A : BV4 A_WIDTH) : BV4 Y_WIDTH :=
  bool Y_WIDTH (if A.unk ≠ 0 then x1 else ofBool (Hw.Cells.parity A.val))

/-- simlib 325 `$reduce_xnor`. -/
def reduce_xnor (A_SIGNED : Bool) (A_WIDTH Y_WIDTH : Nat) (A : BV4 A_WIDTH) : BV4 Y_WIDTH :=
  bool Y_WIDTH (if A.unk ≠ 0 then x1 else ofBool (!Hw.Cells.parity A.val))

/-- simlib 353 `$reduce_bool`. -/
def reduce_bool (A_SIGNED : Bool) (A_WIDTH Y_WIDTH : Nat) (A : BV4 A_WIDTH) : BV4 Y_WIDTH :=
  bool Y_WIDTH (truth A)

/-- simlib 1177 `$logic_not`. -/
def logic_not (A_SIGNED : Bool) (A_WIDTH Y_WIDTH : Nat) (A : BV4 A_WIDTH) : BV4 Y_WIDTH :=
  bool Y_WIDTH (not1 (truth A))

/-- simlib 1198 `$logic_and`. -/
def logic_and (A_SIGNED B_SIGNED : Bool) (A_WIDTH B_WIDTH Y_WIDTH : Nat)
    (A : BV4 A_WIDTH) (B : BV4 B_WIDTH) : BV4 Y_WIDTH :=
  bool Y_WIDTH (and1 (truth A) (truth B))

/-- simlib 1222 `$logic_or`. -/
def logic_or (A_SIGNED B_SIGNED : Bool) (A_WIDTH B_WIDTH Y_WIDTH : Nat)
    (A : BV4 A_WIDTH) (B : BV4 B_WIDTH) : BV4 Y_WIDTH :=
  bool Y_WIDTH (or1 (truth A) (truth B))

/-! ## Comparisons, at `max A_WIDTH B_WIDTH` -/

/-- Operands extended to the wider width (signed if both are). -/
def cmpArgs (s : Bool) (A : BV4 A_WIDTH) (B : BV4 B_WIDTH) :
    BV4 (max A_WIDTH B_WIDTH) × BV4 (max A_WIDTH B_WIDTH) :=
  (ext s _ A, ext s _ B)

/-- `==`: 0 if a known bit differs; else X if any bit is X or Z; else 1. -/
def eqv (a b : BV4 n) : BV4 1 :=
  if (a.val ^^^ b.val) &&& ~~~a.unk &&& ~~~b.unk ≠ 0 then f1
  else if (a.unk ||| b.unk) ≠ 0 then x1 else t1

/-- simlib 690 `$eq`. -/
def eq (A_SIGNED B_SIGNED : Bool) (A_WIDTH B_WIDTH Y_WIDTH : Nat)
    (A : BV4 A_WIDTH) (B : BV4 B_WIDTH) : BV4 Y_WIDTH :=
  let (a, b) := cmpArgs (A_SIGNED && B_SIGNED) A B
  bool Y_WIDTH (eqv a b)

/-- simlib 714 `$ne`. -/
def ne (A_SIGNED B_SIGNED : Bool) (A_WIDTH B_WIDTH Y_WIDTH : Nat)
    (A : BV4 A_WIDTH) (B : BV4 B_WIDTH) : BV4 Y_WIDTH :=
  let (a, b) := cmpArgs (A_SIGNED && B_SIGNED) A B
  bool Y_WIDTH (not1 (eqv a b))

/-- simlib 738 `$eqx`: `===`, X and Z compared as values; never X. -/
def eqx (A_SIGNED B_SIGNED : Bool) (A_WIDTH B_WIDTH Y_WIDTH : Nat)
    (A : BV4 A_WIDTH) (B : BV4 B_WIDTH) : BV4 Y_WIDTH :=
  let (a, b) := cmpArgs (A_SIGNED && B_SIGNED) A B
  bool Y_WIDTH (ofBool (a.val == b.val && a.unk == b.unk))

/-- simlib 762 `$nex`: `!==`. -/
def nex (A_SIGNED B_SIGNED : Bool) (A_WIDTH B_WIDTH Y_WIDTH : Nat)
    (A : BV4 A_WIDTH) (B : BV4 B_WIDTH) : BV4 Y_WIDTH :=
  let (a, b) := cmpArgs (A_SIGNED && B_SIGNED) A B
  bool Y_WIDTH (ofBool !(a.val == b.val && a.unk == b.unk))

/-- simlib 1604 `$bweqx`: per bit `===`. -/
def bweqx (WIDTH : Nat) (A B : BV4 WIDTH) : BV4 WIDTH :=
  ↑(~~~((A.val ^^^ B.val) ||| (A.unk ^^^ B.unk)))

/-- Relational operators: X if any operand bit is X or Z. -/
def rel (A_SIGNED B_SIGNED : Bool) (A_WIDTH B_WIDTH Y_WIDTH : Nat) (A : BV4 A_WIDTH) (B : BV4 B_WIDTH)
    (f : BitVec A_WIDTH → BitVec B_WIDTH → BitVec Y_WIDTH) : BV4 Y_WIDTH :=
  if (A.unk ≠ 0 || B.unk ≠ 0) then bool Y_WIDTH x1 else ↑(f A.val B.val)

/-- simlib 642 `$lt`. -/
def lt (A_SIGNED B_SIGNED : Bool) (A_WIDTH B_WIDTH Y_WIDTH : Nat)
    (A : BV4 A_WIDTH) (B : BV4 B_WIDTH) : BV4 Y_WIDTH :=
  rel A_SIGNED B_SIGNED A_WIDTH B_WIDTH Y_WIDTH A B (Hw.Cells.lt A_SIGNED B_SIGNED A_WIDTH B_WIDTH Y_WIDTH)

/-- simlib 666 `$le`. -/
def le (A_SIGNED B_SIGNED : Bool) (A_WIDTH B_WIDTH Y_WIDTH : Nat)
    (A : BV4 A_WIDTH) (B : BV4 B_WIDTH) : BV4 Y_WIDTH :=
  rel A_SIGNED B_SIGNED A_WIDTH B_WIDTH Y_WIDTH A B (Hw.Cells.le A_SIGNED B_SIGNED A_WIDTH B_WIDTH Y_WIDTH)

/-- simlib 786 `$ge`. -/
def ge (A_SIGNED B_SIGNED : Bool) (A_WIDTH B_WIDTH Y_WIDTH : Nat)
    (A : BV4 A_WIDTH) (B : BV4 B_WIDTH) : BV4 Y_WIDTH :=
  rel A_SIGNED B_SIGNED A_WIDTH B_WIDTH Y_WIDTH A B (Hw.Cells.ge A_SIGNED B_SIGNED A_WIDTH B_WIDTH Y_WIDTH)

/-- simlib 810 `$gt`. -/
def gt (A_SIGNED B_SIGNED : Bool) (A_WIDTH B_WIDTH Y_WIDTH : Nat)
    (A : BV4 A_WIDTH) (B : BV4 B_WIDTH) : BV4 Y_WIDTH :=
  rel A_SIGNED B_SIGNED A_WIDTH B_WIDTH Y_WIDTH A B (Hw.Cells.gt A_SIGNED B_SIGNED A_WIDTH B_WIDTH Y_WIDTH)

/-! ## Arithmetic: any X/Z operand bit makes every result bit X -/

def arith (A_WIDTH B_WIDTH Y_WIDTH : Nat) (A : BV4 A_WIDTH) (B : BV4 B_WIDTH)
    (f : BitVec A_WIDTH → BitVec B_WIDTH → BitVec Y_WIDTH) : BV4 Y_WIDTH :=
  if (A.unk ≠ 0 || B.unk ≠ 0) then allX Y_WIDTH else ↑(f A.val B.val)

/-- simlib 834 `$add`. -/
def add (A_SIGNED B_SIGNED : Bool) (A_WIDTH B_WIDTH Y_WIDTH : Nat)
    (A : BV4 A_WIDTH) (B : BV4 B_WIDTH) : BV4 Y_WIDTH :=
  arith A_WIDTH B_WIDTH Y_WIDTH A B (Hw.Cells.add A_SIGNED B_SIGNED A_WIDTH B_WIDTH Y_WIDTH)

/-- simlib 858 `$sub`. -/
def sub (A_SIGNED B_SIGNED : Bool) (A_WIDTH B_WIDTH Y_WIDTH : Nat)
    (A : BV4 A_WIDTH) (B : BV4 B_WIDTH) : BV4 Y_WIDTH :=
  arith A_WIDTH B_WIDTH Y_WIDTH A B (Hw.Cells.sub A_SIGNED B_SIGNED A_WIDTH B_WIDTH Y_WIDTH)

/-- simlib 882 `$mul`. -/
def mul (A_SIGNED B_SIGNED : Bool) (A_WIDTH B_WIDTH Y_WIDTH : Nat)
    (A : BV4 A_WIDTH) (B : BV4 B_WIDTH) : BV4 Y_WIDTH :=
  arith A_WIDTH B_WIDTH Y_WIDTH A B (Hw.Cells.mul A_SIGNED B_SIGNED A_WIDTH B_WIDTH Y_WIDTH)

/-! ## Shifts: an X/Z shift amount makes every bit X; otherwise X and Z bits move -/

def shiftBy (A_WIDTH B_WIDTH Y_WIDTH : Nat) (A : BV4 A_WIDTH) (B : BV4 B_WIDTH)
    (f : BitVec A_WIDTH → BitVec B_WIDTH → BitVec Y_WIDTH) : BV4 Y_WIDTH :=
  if B.unk ≠ 0 then allX Y_WIDTH else ⟨f A.val B.val, f A.unk B.val⟩

/-- simlib 374 `$shl`. -/
def shl (A_SIGNED B_SIGNED : Bool) (A_WIDTH B_WIDTH Y_WIDTH : Nat)
    (A : BV4 A_WIDTH) (B : BV4 B_WIDTH) : BV4 Y_WIDTH :=
  shiftBy A_WIDTH B_WIDTH Y_WIDTH A B (Hw.Cells.shl A_SIGNED B_SIGNED A_WIDTH B_WIDTH Y_WIDTH)

/-- simlib 398 `$shr`. -/
def shr (A_SIGNED B_SIGNED : Bool) (A_WIDTH B_WIDTH Y_WIDTH : Nat)
    (A : BV4 A_WIDTH) (B : BV4 B_WIDTH) : BV4 Y_WIDTH :=
  shiftBy A_WIDTH B_WIDTH Y_WIDTH A B (Hw.Cells.shr A_SIGNED B_SIGNED A_WIDTH B_WIDTH Y_WIDTH)

/-- simlib 422 `$sshl`. -/
def sshl (A_SIGNED B_SIGNED : Bool) (A_WIDTH B_WIDTH Y_WIDTH : Nat)
    (A : BV4 A_WIDTH) (B : BV4 B_WIDTH) : BV4 Y_WIDTH :=
  shiftBy A_WIDTH B_WIDTH Y_WIDTH A B (Hw.Cells.sshl A_SIGNED B_SIGNED A_WIDTH B_WIDTH Y_WIDTH)

/-- simlib 446 `$sshr`: arithmetic fill copies the top bit, X and Z included. -/
def sshr (A_SIGNED B_SIGNED : Bool) (A_WIDTH B_WIDTH Y_WIDTH : Nat)
    (A : BV4 A_WIDTH) (B : BV4 B_WIDTH) : BV4 Y_WIDTH :=
  shiftBy A_WIDTH B_WIDTH Y_WIDTH A B (Hw.Cells.sshr A_SIGNED B_SIGNED A_WIDTH B_WIDTH Y_WIDTH)

/-! ## Wiring and selection -/

/-- simlib 1246 `$slice`. -/
def slice (OFFSET A_WIDTH Y_WIDTH : Nat) (A : BV4 A_WIDTH) : BV4 Y_WIDTH :=
  ⟨Hw.Cells.slice OFFSET A_WIDTH Y_WIDTH A.val, Hw.Cells.slice OFFSET A_WIDTH Y_WIDTH A.unk⟩

/-- simlib 1261 `$concat`. -/
def concat (A_WIDTH B_WIDTH : Nat) (A : BV4 A_WIDTH) (B : BV4 B_WIDTH) : BV4 (B_WIDTH + A_WIDTH) :=
  ⟨B.val ++ A.val, B.unk ++ A.unk⟩

/-- simlib 1276 `$mux`: `S ? B : A`; with `S` X or Z, bits where `A` and `B` agree and are known. -/
def mux (WIDTH : Nat) (A B : BV4 WIDTH) (S : BV4 1) : BV4 WIDTH :=
  if S.ones ≠ 0 then B else if S.zeros ≠ 0 then A else combine A B

/-- simlib 1622 `$bwmux`: per bit `S[i] ? B[i] : A[i]`. -/
def bwmux (WIDTH : Nat) (A B S : BV4 WIDTH) : BV4 WIDTH :=
  let c := combine A B
  let s1 := S.ones; let s0 := S.zeros; let sx := S.unk
  ⟨(B.val &&& s1) ||| (A.val &&& s0) ||| (c.val &&& sx),
   (B.unk &&& s1) ||| (A.unk &&& s0) ||| (c.unk &&& sx)⟩

/-- simlib 1415 `$tribuf`: `EN ? A : 'bz`. -/
def tribuf (WIDTH : Nat) (A : BV4 WIDTH) (EN : BV4 1) : BV4 WIDTH :=
  if EN.ones ≠ 0 then A else if EN.zeros ≠ 0 then allZ WIDTH else combine A (allZ WIDTH)

end Cells4

/-! ## The two models agree on 0/1 inputs (the child behaves like the parent) -/

theorem BV4.coe_refines (b : BitVec n) : BV4.Refines b ↑b := by
  ext k hk; simp [BV4.ofBitVec]

theorem BV4.toBitVec?_coe (b : BitVec n) : BV4.toBitVec? (↑b : BV4 n) = some b := by
  simp [BV4.toBitVec?, BV4.ofBitVec]

end Hw
