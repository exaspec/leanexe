module

public import LeanExe.Base

@[expose] public section

/-!
`LeanExe.FileNat` imports both conversions as ordinary definitions for proofs and as
meta definitions for the file reader.
-/

namespace LeanExe.FileNat

/-- The number whose base-256 digits, the lowest first, are the bytes `l`. -/
def natOfBytes : List UInt8 → Nat
  | [] => 0
  | b :: l => b.toNat + 256 * natOfBytes l

/-- The number whose base-`b` digits, the lowest first, are `l`. -/
def digitsVal (b : Nat) : List Nat → Nat
  | [] => 0
  | x :: l => x + b * digitsVal b l

/-- The digits of base `b * b` that the adjacent pairs of the base-`b` digits `l` form, the lowest
first. -/
def pairDigits (b : Nat) : List Nat → List Nat
  | x :: y :: l => (x + b * y) :: pairDigits b l
  | l => l

/-- `digitsVal b l` after at most `fuel` rounds of `pairDigits`, each of which halves the list and
squares the base. -/
def pairVal : Nat → Nat → List Nat → Nat
  | 0, b, l => digitsVal b l
  | _ + 1, _, [] => 0
  | _ + 1, _, [x] => x
  | fuel + 1, b, l => pairVal fuel (b * b) (pairDigits b l)

/-- `natOfBytes l`, computed by rounds of `pairDigits` from the bytes.  The kernel's evaluation of
`natOfBytes` forms the number of every suffix of `l` and keeps each, which for `n` bytes takes
memory in proportion to `n ^ 2`.  That of `natOfBytesPaired` forms numbers of about `n` bytes in
all in each of about `log₂ n` rounds. -/
def natOfBytesPaired (l : List UInt8) : Nat :=
  pairVal 64 256 (l.map UInt8.toNat)

end LeanExe.FileNat
