module

public import LeanExe.Base

@[expose] public section

/-!
The programs of the exports `reluBounds` and `lipschitzRange`.  Each input is a 32-bit two's
complement word in the low bits of a 64-bit word, read as a fixed-point number with 16 fractional
bits.  `fits` tests that the high 32 bits are zero, and `low32` extends the sign of the low 32
bits with two shifts of an `Int64`.  Every product and sum below stays inside `Int64`: the inputs
lie in `[-2^31, 2^31)`, so a product of two of them has magnitude at most `2^62` and a product
with `2^16` at most `2^48`.

`reluBounds` tests a proposed pair of lines in units of `2^-32`.  The slack of the lower line,
`max 0 x - (a x + b)`, is convex with its kink at 0, so it is nonnegative on `[l, u]` when it is
nonnegative at `l`, at `u`, and at 0 when `l ≤ 0 ≤ u`, where the test is `b ≤ 0`.  The slack of the
upper line, `c x + d - max 0 x`, is concave, so the ends suffice.

`lipschitzRange` returns the status and the signed numerators, in units of `2^-33`, of the ends
`(A + B ∓ M h) / 2` of the range: `2^16 (A + B) ∓ M H` for the integers `A`, `B`, `H`, and `M` of
the inputs.  The measurements are compatible when `|B - A| ≤ M h`, which is
`|B - A| 2^16 ≤ M H` in units of `2^-32`.
-/

namespace Examples.ExactBounds

/-- Whether the high 32 bits of `w` are zero. -/
@[inline] def fits (w : UInt64) : Bool := w < 0x100000000

/-- The 32-bit two's complement integer in the low bits of `w`. -/
@[inline] def low32 (w : UInt64) : Int64 := (w <<< 32).toInt64 >>> 32

/-- The status of the claim `a x + b ≤ max 0 x ≤ c x + d` on `[l, u]`: 3 for malformed input,
0 when the claim holds, and 2 when it fails. -/
def reluBounds (l u a b c d : UInt64) : UInt64 :=
  if fits l && fits u && fits a && fits b && fits c && fits d then
    let L := low32 l
    let U := low32 u
    let A := low32 a
    let B := low32 b
    let C := low32 c
    let D := low32 d
    if L ≤ U then
      if A * L + B * 65536 ≤ max L 0 * 65536 && A * U + B * 65536 ≤ max U 0 * 65536 &&
          (U < 0 || 0 < L || B ≤ 0) &&
          max L 0 * 65536 ≤ C * L + D * 65536 && max U 0 * 65536 ≤ C * U + D * 65536 then 0
      else 2
    else 3
  else 3

/-- The status and the words of the signed numerators of the range of a function with the values
`A` at 0 and `B` at `h` and the Lipschitz bound `M` on `[0, h]`: 3 with zero ends for malformed
input or a negative `h` or `M`, 2 with zero ends for incompatible measurements, and 0 with the
ends otherwise. -/
def lipschitzRange (a b h m : UInt64) : UInt64 × UInt64 × UInt64 :=
  if fits a && fits b && fits h && fits m then
    let A := low32 a
    let B := low32 b
    let H := low32 h
    let M := low32 m
    if 0 ≤ H && 0 ≤ M then
      let S := (A + B) * 65536
      let W := M * H
      let D := (B - A) * 65536
      if D ≤ W && -W ≤ D then (0, (S - W).toUInt64, (S + W).toUInt64) else (2, 0, 0)
    else (3, 0, 0)
  else (3, 0, 0)

end Examples.ExactBounds
