module

public import Library.Numerics.LinearAlgebra.Interval.Program

@[expose] public section

/-!
An interval dot product in binary64 by error inflation.  The weights `w` and the ends `lo` and
`hi` of the input intervals are parallel arrays of one length, as for
`Library.Numerics.LinearAlgebra.Interval.intervalDot`.  The program sums the products of the
weights with the sign-selected ends rounded to nearest, left to right from 0, computes with
outward rounding an upper bound `E` on the error of those sums from the magnitude bound of
`Library.Numerics.Reductions.Binary64.dot_bound`, and widens the two sums by `E`.  The result has
status 0 when it is accepted, 1 when the input is valid and the program does not certify it, and
3 when the input is invalid.
-/

namespace Library.Numerics.LinearAlgebra.Inflated

open Library.Numerics.Bounds Library.Numerics.Interval
open Library.Numerics.LinearAlgebra.Interval (validDot)

/-- The end of `[l, u]` whose product with `w` is smallest, for `up = false`, or largest. -/
def selEnd (up : Bool) (w l u : Float) : Float :=
  if 0.0 ≤ w then (if up then u else l) else (if up then l else u)

/-- `Σᵢ w[i] selEnd up w[i] lo[i] hi[i]`, each product and each sum rounded to nearest, in the
order of the indices from 0. -/
def selDot (up : Bool) (w lo hi : Array Float) : Float :=
  LeanExe.loop w.size.toUInt64 0.0 fun i acc =>
    acc + w[i.toNat]! * selEnd up w[i.toNat]! lo[i.toNat]! hi[i.toNat]!

/-- `|w| max(|l|, |u|)` rounded up. -/
def magTerm (w l u : Float) : Checked :=
  outMul true w.abs (fmax l.abs u.abs)

/-- An upper bound on `Σᵢ |w[i]| max(|lo[i]|, |hi[i]|)`: the terms of `magTerm` added from 0 with
`outAdd` rounded up, or status 1 when a step overflows. -/
def magBound (w lo hi : Array Float) : Checked :=
  LeanExe.loop w.size.toUInt64 (⟨0, 0.0⟩ : Checked) fun i s =>
    let t := magTerm w[i.toNat]! lo[i.toNat]! hi[i.toNat]!
    if s.status == 0 && t.status == 0 then outAdd true s.value t.value else rejectedChecked

/-- `2^-1074`, the smallest positive binary64 value. -/
def minSub : Float := Float.ofBits 1

/-- `2^1021`, the bound of `dot_bound` on the sum of the magnitudes of the products. -/
def magLimit : Float := Float.ofBits 0x7FC0000000000000

/-- `n / (2^53 - n) m + n 2^-1074` rounded up, for `1 ≤ n < 2^52`: the error bound of
`dot_bound` for `n` products whose magnitudes sum to at most `m`. -/
def budget (n : UInt64) (m : Float) : Checked :=
  let nf := n.toFloat
  let g := outDiv true nf (9007199254740992 - n).toFloat
  let t := outMul true nf minSub
  if g.status == 0 && t.status == 0 then
    let s := outMul true g.value m
    if s.status == 0 then outAdd true s.value t.value else rejectedChecked
  else rejectedChecked

/-- An interval of `Σᵢ w[i] z[i]` for every `z` with `lo[i] ≤ z[i] ≤ hi[i]`: the sums of the
products with the sign-selected ends rounded to nearest, moved outward by the error bound of
`budget` and rounded outward; the point 0 for empty input, status 1 for `2^52` terms or more or
a magnitude bound above `2^1021`, and status 3 for invalid input. -/
def dotEnclosure (w lo hi : Array Float) : Interval :=
  if validDot w lo hi then
    let n := w.size.toUInt64
    if n == 0 then ⟨0, 0.0, 0.0⟩
    else if n < 4503599627370496 then
      let m := magBound w lo hi
      if m.status == 0 && m.value ≤ magLimit then
        let e := budget n m.value
        if e.status == 0 then
          join true (outSub false (selDot false w lo hi) e.value)
            (outAdd true (selDot true w lo hi) e.value)
        else rejected
      else rejected
    else rejected
  else ⟨3, 0.0, 0.0⟩

end Library.Numerics.LinearAlgebra.Inflated
