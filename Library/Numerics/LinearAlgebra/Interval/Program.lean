module

public import Library.Numerics.Interval.Program
public import LeanExe.Dialect.Loop

@[expose] public section

/-!
Interval linear algebra in binary64 with outward rounding.  The weights `w` and the ends `lo` and
`hi` of the input intervals are parallel arrays of one length, and the result is an interval of
`Library.Numerics.Interval` with status 0 when it is accepted, 1 when a rounded product, sum, or
outward step leaves the finite range, and 3 when the input is invalid.
-/

namespace Library.Numerics.LinearAlgebra.Interval

open Library.Numerics.Bounds Library.Numerics.Interval

/-- Whether `lo` and `hi` have the length of `w`, every element is finite, and `lo[i] ≤ hi[i]` at
every index. -/
def validDot (w lo hi : Array Float) : Bool :=
  let n := w.size.toUInt64
  if lo.size.toUInt64 == n && hi.size.toUInt64 == n then
    LeanExe.loop n true fun i ok =>
      ok && (finite w[i.toNat]! && finite lo[i.toNat]! && finite hi[i.toNat]! &&
        lo[i.toNat]! ≤ hi[i.toNat]!)
  else false

/-- An interval of `w z` for `z` in `[l, u]`: the product with the lower end rounded down and the
product with the upper end rounded up for `w ≥ 0`, and the ends exchanged otherwise. -/
def dotTerm (w l u : Float) : Interval :=
  if 0.0 ≤ w then join true (outMul false w l) (outMul true w u)
  else join true (outMul false w u) (outMul true w l)

/-- An interval of `Σᵢ w[i] z[i]` for every `z` with `lo[i] ≤ z[i] ≤ hi[i]`, the terms added in
the order of the indices from the point 0, or status 3 for invalid input. -/
def intervalDot (w lo hi : Array Float) : Interval :=
  if validDot w lo hi then
    LeanExe.loop w.size.toUInt64 (⟨0, 0.0, 0.0⟩ : Interval) fun i s =>
      add s (dotTerm w[i.toNat]! lo[i.toNat]! hi[i.toNat]!)
  else ⟨3, 0.0, 0.0⟩

end Library.Numerics.LinearAlgebra.Interval
