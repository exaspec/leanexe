module

public import Library.Numerics.Integration.Simpson.Program

@[expose] public section

/-!
An adaptive validated cover of `[a, b]` for the integral of a polynomial `p(x) = Σₖ c[k] xᵏ`.  A
march holds a point `t` with `a ≤ t ≤ b`, a proposed cell length `h`, and an interval `sum` of
`∫ₐᵗ p`.  Each of at most `fuel` steps proposes the cell `[t, y]` with `y = t + h`, or `y = b` when
`t + h` does not lie below `b`, encloses `∫ₜʸ p` by Simpson's rule on that cell with the certificate
that `simpsonCell` computes, and accepts the cell, adding its interval to `sum`, moving `t` to `y`,
and doubling `h`, when the interval's width meets the cell's share `tol (y - t) / (b - a)` of the
tolerance; it accepts the cell and keeps `h` when the cell is no longer than `2 (b - a) / fuel`, the
length at which the budget still covers `[a, b]`; otherwise it halves `h`.  The rule that chooses the cells is a heuristic: a step adds
only a cell with `t < y ≤ b` whose interval is accepted, so whatever it chooses, `sum` encloses the
integral over the part of `[a, b]` that the march has covered.  When the budget ends before the
march reaches `b`, one last cell `[t, b]` closes the cover.  The result has status 0 when an upward
bound of its width is at most `tol`, status 2 when it is a sound enclosure whose width bound exceeds
`tol`, 1 when an interval left the finite range, and 3 for invalid input.
-/

namespace Library.Numerics.Integration.Adaptive

open Library.Numerics.Bounds Library.Numerics.Interval Library.Numerics.Polynomial
open Library.Numerics.Integration (cellWidth coeffsFinite)
open Library.Numerics.Integration.Simpson (cellValue cellError midI d4Bound)
open Library.Numerics.LinearAlgebra.Interval.Contraction (widen)

/-- An interval of `∫ₓʸ p` by Simpson's rule on the one cell `[x, y]`: the interval of the width
times the interval of `(p(x) + 4 p(m) + p(y))/6`, with `p` on an interval of the exact midpoint
`m`, widened by an upward bound of `M (y - x)⁵ / 2880` for the bound `M` of `|p⁗|` on the cell. -/
def simpsonCell (c : Array Float) (x y : Float) : Interval :=
  let P := hornerI c ⟨0, x, x⟩
  let Q := hornerI c (midI x y)
  let S := hornerI c ⟨0, y, y⟩
  let D := d4Bound c x y
  let R := cellError x y D.hi
  if P.status == 0 && Q.status == 0 && S.status == 0 && D.status == 0 && R.status == 0 then
    widen (mul (cellWidth x y) (cellValue P.lo P.hi Q.lo Q.hi S.lo S.hi)) R.value
  else ⟨1, 0.0, 0.0⟩

/-- One step of the march `(done, t, h, sum)` toward `b` with the tolerance `tol` for `[a, b]` and
the budget `fuel`: the proposed cell is accepted and the length doubled when its interval's width is
at most `tol (y - t) / (b - a)`, and accepted with the length kept when its length is at most
`2 (b - a) / fuel`, so that a tolerance that the cells cannot meet does not stop the march; otherwise
the length is halved. -/
def marchStep (c : Array Float) (a b tol : Float) (fuel : UInt64)
    (m : UInt64 × Float × Float × Interval) : UInt64 × Float × Float × Interval :=
  if m.1 == 0 && m.2.2.2.status == 0 then
    let t := m.2.1
    let h := m.2.2.1
    let y := if t + h < b then t + h else b
    if finite y && t < y && y ≤ b then
      let e := simpsonCell c t y
      if e.status == 0 && e.hi - e.lo ≤ tol * ((y - t) / (b - a)) then
        (if y == b then 1 else 0, y, h + h, add m.2.2.2 e)
      else if e.status == 0 && y - t ≤ (b - a) * (2.0 / fuel.toFloat) then
        (if y == b then 1 else 0, y, h, add m.2.2.2 e)
      else (0, t, 0.5 * h, m.2.2.2)
    else (0, t, h, m.2.2.2)
  else m

/-- The march over `[a, b]` with at most `fuel` steps from the cell length `(b - a)/8`. -/
def march (c : Array Float) (a b tol : Float) (fuel : UInt64) : UInt64 × Float × Float × Interval :=
  LeanExe.loop fuel (if a == b then 1 else 0, a, 0.125 * (b - a), ⟨0, 0.0, 0.0⟩) fun _ m =>
    marchStep c a b tol fuel m

/-- Whether `a ≤ b` are finite, `tol` is finite and not negative, the coefficients are finite and
at most `2^12`, and the budget is at most `2^20` steps. -/
def validAdaptive (c : Array Float) (a b tol : Float) (fuel : UInt64) : Bool :=
  finite a && finite b && a ≤ b && finite tol && 0.0 ≤ tol && coeffsFinite c &&
    c.size.toUInt64 ≤ 4096 && fuel ≤ 1048576

/-- An interval of `∫ₐᵇ p` from at most `fuel` cells placed by a march, and one more that closes
the cover when the budget ends first.  Status 0 when an upward bound of the width is at most `tol`,
2 for a sound enclosure otherwise, 1 when an interval left the finite range, and 3 for invalid
input. -/
def integrateAdaptive (c : Array Float) (a b tol : Float) (fuel : UInt64) : Interval :=
  if validAdaptive c a b tol fuel then
    let m := march c a b tol fuel
    let s := if m.1 == 1 then m.2.2.2 else add m.2.2.2 (simpsonCell c m.2.1 b)
    if s.status == 0 then
      let w := outSub true s.hi s.lo
      if w.status == 0 && w.value ≤ tol then s else ⟨2, s.lo, s.hi⟩
    else ⟨1, 0.0, 0.0⟩
  else ⟨3, 0.0, 0.0⟩

end Library.Numerics.Integration.Adaptive
