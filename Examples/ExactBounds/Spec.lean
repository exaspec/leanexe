module

public import LeanExe.Base
public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Bounds.Basic

@[expose] public section

/-!
The specifications of the exports `reluBounds` and `lipschitzRange` over the reals, with no
reference to the programs.  Each input is a signed fixed-point number with 16 fractional bits: a
32-bit two's complement word in the low bits of a 64-bit word, whose high 32 bits must be zero.
Each status is a function of the input words: 3 for malformed input, a word with nonzero high
bits or values outside the request's domain, which takes precedence, 2 for a false claim or
incompatible measurements, and 0 otherwise.
-/

namespace Examples.ExactBounds

/-- A word holds a well-formed input when its high 32 bits are zero. -/
abbrev Fits (w : UInt64) : Prop := w.toNat < 2 ^ 32

/-- The integer of the 32-bit two's complement word in the low bits of `w`. -/
def raw (w : UInt64) : ℤ :=
  if w.toNat % 2 ^ 32 < 2 ^ 31 then ((w.toNat % 2 ^ 32 : ℕ) : ℤ)
  else ((w.toNat % 2 ^ 32 : ℕ) : ℤ) - 2 ^ 32

/-- The real number that an input word represents: its integer times `2^-16`. -/
noncomputable def val (w : UInt64) : ℝ := (raw w : ℝ) / 2 ^ 16

/-! ## Affine bounds on ReLU -/

/-- The inputs `l`, `u`, `a`, `b`, `c`, and `d` of `reluBounds` are well formed when every word
fits and `val l ≤ val u`, the order of the signed values.  A singleton interval,
`val l = val u`, is well formed. -/
def ReluWellFormed (l u a b c d : UInt64) : Prop :=
  Fits l ∧ Fits u ∧ Fits a ∧ Fits b ∧ Fits c ∧ Fits d ∧ val l ≤ val u

/-- The claim: `val a * x + val b ≤ max 0 x ≤ val c * x + val d` at every real `x` with
`val l ≤ x ≤ val u`, equality allowed. -/
def ReluClaim (l u a b c d : UInt64) : Prop :=
  ∀ x : ℝ, val l ≤ x → x ≤ val u →
    val a * x + val b ≤ max 0 x ∧ max 0 x ≤ val c * x + val d

open Classical in
/-- The status of `reluBounds`: 3 for malformed input, 0 when the claim holds, and 2 when it
fails. -/
noncomputable def reluStatus (l u a b c d : UInt64) : UInt64 :=
  if ReluWellFormed l u a b c d then (if ReluClaim l u a b c d then 0 else 2) else 3

/-! ## The range of a Lipschitz function with two known values -/

/-- `f` takes the value `A` at 0 and `B` at `h`, and `|f x - f y| ≤ M |x - y|` for all `x` and
`y` in the closed interval `[0, h]`. -/
def Admissible (A B h M : ℝ) (f : ℝ → ℝ) : Prop :=
  f 0 = A ∧ f h = B ∧ ∀ x ∈ Set.Icc 0 h, ∀ y ∈ Set.Icc 0 h, |f x - f y| ≤ M * |x - y|

/-- The values of the admissible functions at the real points of `[0, h]`. -/
def Values (A B h M : ℝ) : Set ℝ :=
  {v | ∃ f, Admissible A B h M f ∧ ∃ t ∈ Set.Icc 0 h, f t = v}

/-- The words `a`, `b`, `h`, and `m` of the inputs `A`, `B`, `h`, and `M` of `lipschitzRange`
are well formed when every word fits and `val h` and `val m` are nonnegative. -/
def RangeWellFormed (a b h m : UInt64) : Prop :=
  Fits a ∧ Fits b ∧ Fits h ∧ Fits m ∧ 0 ≤ val h ∧ 0 ≤ val m

/-- The measurements are compatible when some function `f` is `Admissible` for the inputs'
values. -/
def Compatible (a b h m : UInt64) : Prop :=
  ∃ f, Admissible (val a) (val b) (val h) (val m) f

/-- The real lower end of the range, `(A + B - M h) / 2`. -/
noncomputable def lowerEnd (A B h M : ℝ) : ℝ := (A + B - M * h) / 2

/-- The real upper end of the range, `(A + B + M h) / 2`. -/
noncomputable def upperEnd (A B h M : ℝ) : ℝ := (A + B + M * h) / 2

/-- The signed numerator of the lower end in units of `2^-33`, from the inputs' integers. -/
def lowerNum (a b h m : UInt64) : ℤ := 2 ^ 16 * (raw a + raw b) - raw m * raw h

/-- The signed numerator of the upper end in units of `2^-33`. -/
def upperNum (a b h m : UInt64) : ℤ := 2 ^ 16 * (raw a + raw b) + raw m * raw h

open Classical in
/-- The result `(status, lo, hi)` of `lipschitzRange`: 3 and zero ends for malformed input, 2 and
zero ends for incompatible measurements, and otherwise 0 and the two's complement words of the
numerators. -/
noncomputable def rangeResult (a b h m : UInt64) : UInt64 × UInt64 × UInt64 :=
  if RangeWellFormed a b h m then
    if Compatible a b h m then
      (0, (Int64.ofInt (lowerNum a b h m)).toUInt64, (Int64.ofInt (upperNum a b h m)).toUInt64)
    else (2, 0, 0)
  else (3, 0, 0)

end Examples.ExactBounds
