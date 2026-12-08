module

public import LeanExe.Dialect.Loop
public import LeanExe.Dialect.Build

@[expose] public section

/-!
An interval channel contraction in binary32 for a GPU thread per output, by error inflation.  The
weights `W` of `m` rows and `n` columns are stored by rows, the bias `b` has `m` elements, and the
ends `lo` and `hi` hold `s` boxes of `n` intervals with the channel first, interval `j` of box `k`
at `j s + k`, as in `Library.Numerics.LinearAlgebra.Interval.Channel`.  Output `e < t`, for row
`e / s` and box `e % s`, is a word whose low 32 bits are the bits of the lower end and whose high
32 bits are those of the upper end of an interval that contains coordinate `e / s` of `W z + b`
for every `z` of box `e % s`; or `rejected` when its input is invalid (a nonfinite element, a
reversed interval, or dimensions that do not fit), and `beyond` when a valid input exceeds the
limits (a magnitude above `2^50` or `n ≥ 2^16`).  Every operation
is binary32 rounded to nearest: the sums of the products with the sign-selected ends, the sum of
the magnitudes `|W_ij| max(|lo_j|, |hi_j|)`, and a widening at least as large as their errors and
its own.
-/

namespace Library.Numerics.LinearAlgebra.Interval.Channel32

/-- The output of a coordinate whose input is invalid: two canonical NaNs, `0x7FC000007FC00000`. -/
def rejected : UInt64 := 9205357640488583168

/-- The output of a coordinate whose valid input lies beyond the limits: two NaNs with the sign
set, `0xFFC00000FFC00000`. -/
def beyond : UInt64 := 18428729679490842624

/-- The largest finite binary32 value, `0x7F7FFFFF`. -/
@[inline] def maxF : Float32 := Float32.ofBits (2139095039 : UInt64).toUInt32

/-- `2^50`, the bound of every checked magnitude. -/
@[inline] def zBound : Float32 := Float32.ofBits (1484783616 : UInt64).toUInt32

/-- `2^-125`, the absolute term of the widening. -/
@[inline] def tiny : Float32 := Float32.ofBits (16777216 : UInt64).toUInt32

/-- `(n + 4) 2^-23` for `n < 2^16`: the value `1 + (n + 4) 2^-23` from its bits, minus 1. -/
@[inline] def scale (n : UInt64) : Float32 := Float32.ofBits (1065353220 + n).toUInt32 - 1.0

/-- The interval of coordinate `e / s` of `W z + b` over box `e % s`, packed in a word, for the
`t` outputs; `rejected` for an output whose input is invalid and `beyond` for one beyond the
limits. -/
def chanAffine32 (W b lo hi : Array Float32) (m n s t : UInt64) : Array UInt64 :=
  LeanExe.build t fun e =>
    let i := e / s
    let k := e % s
    let bi := b[i.toNat]!
    let valid := LeanExe.loop n true fun j acc =>
      acc && (decide (W[(i * n + j).toNat]!.abs ≤ maxF) &&
        decide (lo[(j * s + k).toNat]!.abs ≤ maxF) &&
        decide (hi[(j * s + k).toNat]!.abs ≤ maxF) &&
        decide (lo[(j * s + k).toNat]! ≤ hi[(j * s + k).toNat]!))
    let small := LeanExe.loop n true fun j acc =>
      acc && (decide (W[(i * n + j).toNat]!.abs ≤ zBound) &&
        decide (lo[(j * s + k).toNat]!.abs ≤ zBound) &&
        decide (hi[(j * s + k).toNat]!.abs ≤ zBound))
    let sl := LeanExe.loop n 0.0 fun j acc =>
      acc + W[(i * n + j).toNat]! *
        (if 0.0 ≤ W[(i * n + j).toNat]! then lo[(j * s + k).toNat]! else hi[(j * s + k).toNat]!)
    let su := LeanExe.loop n 0.0 fun j acc =>
      acc + W[(i * n + j).toNat]! *
        (if 0.0 ≤ W[(i * n + j).toNat]! then hi[(j * s + k).toNat]! else lo[(j * s + k).toNat]!)
    let mg := LeanExe.loop n 0.0 fun j acc =>
      acc + W[(i * n + j).toNat]!.abs *
        (if lo[(j * s + k).toNat]!.abs ≤ hi[(j * s + k).toNat]!.abs then hi[(j * s + k).toNat]!.abs
          else lo[(j * s + k).toNat]!.abs)
    let r := (mg + bi.abs + tiny) * scale n
    let l := (sl + bi) - r
    let u := (su + bi) + r
    if n < 4294967296 && m < 4294967296 && s < 4294967296 && t == m * s &&
        decide (bi.abs ≤ maxF) && valid then
      if n < 65536 && decide (bi.abs ≤ zBound) && small then
        l.toBits.toUInt64 + u.toBits.toUInt64 * 4294967296
      else beyond
    else rejected

end Library.Numerics.LinearAlgebra.Interval.Channel32
