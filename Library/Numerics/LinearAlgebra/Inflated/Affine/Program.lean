module

public import Library.Numerics.LinearAlgebra.Inflated.Program
public import Library.Numerics.LinearAlgebra.Interval.Affine.Program

@[expose] public section

/-!
The interval affine map `y = W z + b` by error inflation.  The input and the result are those of
`Library.Numerics.LinearAlgebra.Interval.Affine.intervalAffine`: the weight matrix `W` of `m` rows
and `n` columns stored by rows, the bias `b` of `m` elements, the ends `lo` and `hi` of the input
box of `n` intervals, and an `IntervalVec` with status 0 when every row is accepted, 1 when a row
is rejected, and 3 for invalid input.  Row `i` is the computation of
`Library.Numerics.LinearAlgebra.Inflated.dotEnclosure` after its input check, on the `n` weights
from `i n`, with `b[i]` added outward at the end.
-/

namespace Library.Numerics.LinearAlgebra.Inflated.Affine

open Library.Numerics.Bounds Library.Numerics.Interval
open Library.Numerics.LinearAlgebra.Interval.Affine (IntervalVec validAffine collect)

/-- `Σⱼ W[off + j] selEnd up W[off + j] lo[j] hi[j]` for `j < n`, each product and each sum
rounded to nearest, in the order of `j` from 0. -/
def selDotAt (up : Bool) (W lo hi : Array Float) (off n : UInt64) : Float :=
  LeanExe.loop n 0.0 fun j acc =>
    acc + W[(off + j).toNat]! * selEnd up W[(off + j).toNat]! lo[j.toNat]! hi[j.toNat]!

/-- An upper bound on `Σⱼ |W[off + j]| max(|lo[j]|, |hi[j]|)` for `j < n`, rounded up, or
status 1 when a step overflows. -/
def magBoundAt (W lo hi : Array Float) (off n : UInt64) : Checked :=
  LeanExe.loop n (⟨0, 0.0⟩ : Checked) fun j s =>
    let t := magTerm W[(off + j).toNat]! lo[j.toNat]! hi[j.toNat]!
    if s.status == 0 && t.status == 0 then outAdd true s.value t.value else rejectedChecked

/-- An interval of `Σⱼ W[off + j] zⱼ` for every `z` with `lo[j] ≤ zⱼ ≤ hi[j]`, `j < n`: the sums of
`selDotAt` moved outward by the error bound of `budget` and rounded outward; the point 0 for
`n = 0`, and status 1 for `2^52` terms or more or a magnitude bound above `2^1021`. -/
def rowEnclosure (W lo hi : Array Float) (off n : UInt64) : Interval :=
  if n == 0 then ⟨0, 0.0, 0.0⟩
  else if n < 4503599627370496 then
    let m := magBoundAt W lo hi off n
    if m.status == 0 && m.value ≤ magLimit then
      let e := budget n m.value
      if e.status == 0 then
        join true (outSub false (selDotAt false W lo hi off n) e.value)
          (outAdd true (selDotAt true W lo hi off n) e.value)
      else rejected
    else rejected
  else rejected

/-- Intervals of the coordinates of `W z + b` for every `z` in the box `[lo, hi]`: each row's
enclosure by error inflation with `b[i]` added outward, or status 3 for invalid input. -/
def intervalAffineInflated (W b lo hi : Array Float) (m n : UInt64) : IntervalVec :=
  if validAffine W b lo hi m n then
    collect (LeanExe.build m fun i => add (rowEnclosure W lo hi (i * n) n) (point b[i.toNat]!)) m
  else ⟨3, #[], #[]⟩

end Library.Numerics.LinearAlgebra.Inflated.Affine
