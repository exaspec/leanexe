module

public import Library.Numerics.LinearAlgebra.Inflated.Program
public import Library.Numerics.LinearAlgebra.Interval.Affine.Program

@[expose] public section

/-!
The interval matrix product by error inflation.  A point matrix `A` of `m` rows and `k` columns
and the ends `lo` and `hi` of a box of matrices of `k` rows and `p` columns are stored by rows, as
for `Library.Numerics.LinearAlgebra.Float64.matMul`.  Entry `(i, j)` of the result, at index
`i p + j`, is the computation of `Library.Numerics.LinearAlgebra.Inflated.dotEnclosure` after its
input check on row `i` of `A` and column `j` of the box: the two sign-selected sums rounded to
nearest in the order of `t` from 0, the magnitude bound rounded up, and the error bound that
widens them.  The result holds a status with four arrays of `m p` words: the lower and the upper
ends, the magnitude bounds, and the error bounds; status 0 when every entry is accepted, 1 when an
entry is rejected, and 3 for invalid input, with empty arrays for statuses 1 and 3.
-/

namespace Library.Numerics.LinearAlgebra.Inflated.MatMul

open Library.Numerics.Bounds Library.Numerics.Interval
open Library.Numerics.LinearAlgebra.Inflated (selEnd magTerm budget magLimit)
open Library.Numerics.LinearAlgebra.Interval.Affine (allFinite validBox)

/-- An entry of the product: its status, its two ends, its magnitude bound, and its error
bound. -/
structure Entry where
  status : UInt64
  lo : Float
  hi : Float
  mag : Float
  err : Float
  deriving Inhabited

/-- A matrix of intervals with its magnitude and error matrices: a status with four arrays. -/
structure IntervalMat where
  status : UInt64
  lo : Array Float
  hi : Array Float
  mag : Array Float
  err : Array Float
  deriving Inhabited

/-- `Σₜ A[aoff + t] selEnd up A[aoff + t] lo[t p + j] hi[t p + j]` for `t < k`, each product and
each sum rounded to nearest, in the order of `t` from 0. -/
def selDotCol (up : Bool) (A lo hi : Array Float) (aoff j p k : UInt64) : Float :=
  LeanExe.loop k 0.0 fun t acc =>
    acc + A[(aoff + t).toNat]! * selEnd up A[(aoff + t).toNat]! lo[(t * p + j).toNat]!
      hi[(t * p + j).toNat]!

/-- An upper bound on `Σₜ |A[aoff + t]| max(|lo[t p + j]|, |hi[t p + j]|)` for `t < k`, rounded up,
or status 1 when a step overflows. -/
def magBoundCol (A lo hi : Array Float) (aoff j p k : UInt64) : Checked :=
  LeanExe.loop k (⟨0, 0.0⟩ : Checked) fun t s =>
    let u := magTerm A[(aoff + t).toNat]! lo[(t * p + j).toNat]! hi[(t * p + j).toNat]!
    if s.status == 0 && u.status == 0 then outAdd true s.value u.value else rejectedChecked

/-- An entry of the product: the enclosure of `Σₜ A[aoff + t] zₜ` for every `z` with
`lo[t p + j] ≤ zₜ ≤ hi[t p + j]`, `t < k`, with its magnitude bound and its error bound; the point 0
with zero bounds for `k = 0`, and status 1 for `2^52` terms or more or a magnitude bound above
`2^1021`. -/
def entry (A lo hi : Array Float) (aoff j p k : UInt64) : Entry :=
  if k == 0 then ⟨0, 0.0, 0.0, 0.0, 0.0⟩
  else if k < 4503599627370496 then
    let s := magBoundCol A lo hi aoff j p k
    if s.status == 0 && s.value ≤ magLimit then
      let e := budget k s.value
      if e.status == 0 then
        let r := join true (outSub false (selDotCol false A lo hi aoff j p k) e.value)
          (outAdd true (selDotCol true A lo hi aoff j p k) e.value)
        ⟨r.status, r.lo, r.hi, s.value, e.value⟩
      else ⟨1, 0.0, 0.0, 0.0, 0.0⟩
    else ⟨1, 0.0, 0.0, 0.0, 0.0⟩
  else ⟨1, 0.0, 0.0, 0.0, 0.0⟩

/-- Whether `m`, `k`, and `p` are below `2^32`, `A` has `m k` finite elements, and `lo` and `hi`
have `k p` finite elements with `lo[e] ≤ hi[e]`. -/
def validProd (A lo hi : Array Float) (m k p : UInt64) : Bool :=
  if m < 4294967296 && k < 4294967296 && p < 4294967296 && A.size.toUInt64 == m * k then
    allFinite A && validBox lo hi (k * p)
  else false

/-- The matrix of the `c` entries `es`: status 0 with their four fields when every entry is
accepted, and status 1 with empty arrays otherwise. -/
def collectMat (es : Array Entry) (c : UInt64) : IntervalMat :=
  if LeanExe.loop c true fun e ok => ok && es[e.toNat]!.status == 0 then
    ⟨0, LeanExe.build c fun e => es[e.toNat]!.lo, LeanExe.build c fun e => es[e.toNat]!.hi,
      LeanExe.build c fun e => es[e.toNat]!.mag, LeanExe.build c fun e => es[e.toNat]!.err⟩
  else ⟨1, #[], #[], #[], #[]⟩

/-- Intervals of the entries of `A Z` for every matrix `Z` in the box `[lo, hi]`, with the
magnitude and error matrices of the error-inflated enclosures, or status 3 for invalid input. -/
def intervalMatMul (A lo hi : Array Float) (m k p : UInt64) : IntervalMat :=
  if validProd A lo hi m k p then
    collectMat (LeanExe.build (m * p) fun e => entry A lo hi (e / p * k) (e % p) p k) (m * p)
  else ⟨3, #[], #[], #[], #[]⟩

end Library.Numerics.LinearAlgebra.Inflated.MatMul
