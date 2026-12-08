module

public import Library.Numerics.Integration.Program

@[expose] public section

/-!
Simpson's rule with a checked remainder.  A mesh is an array `xs` of binary64 points from `a` to
`b` in nondecreasing order, as in the panel integrator.  `integrateSimpson` takes intervals
`[vlo[i], vhi[i]]` of the integrand at the points, intervals `[mlo[i], mhi[i]]` of the integrand at
the exact midpoints `(xᵢ + xᵢ₊₁)/2` of the cells, which binary64 need not represent, and bounds
`d4[i]` of the fourth derivative on the cells.  It encloses
`Σᵢ hᵢ (f(xᵢ) + 4 f(mᵢ) + f(xᵢ₊₁))/6` by the panel integrator's `integratePanels` with intervals
of `(f(xᵢ) + 4 f(mᵢ) + f(xᵢ₊₁))/6` as the cells' intervals, and widens it by an upper bound of
`Σᵢ d4[i] hᵢ⁵ / 2880` with the quadrature contractions' `widen`.  `simpsonPolynomial` computes the
three inputs for the polynomial `Σₖ c[k] xᵏ`: the interval Horner rule at each point and on an
interval of each exact midpoint, and a bound of `|p⁗|` on each cell by the interval Horner rule on
the coefficients of `p⁗`.  The results are intervals of the library with status 0 when accepted, 1
when a rounded value or an outward step leaves the finite range, and 3 for invalid input.
-/

namespace Library.Numerics.Integration.Simpson

open Library.Numerics.Bounds Library.Numerics.Interval Library.Numerics.Polynomial
open Library.Numerics.Integration (validNodes validMesh coeffsFinite integratePanels)
open Library.Numerics.LinearAlgebra.Interval.Contraction (widen)

/-- Whether `xs` is a mesh of `[a, b]` with `mlo.size` cells, `mlo` and `mhi` hold a finite ordered
interval for each cell, `vlo` and `vhi` one for each point, and `d4` a finite bound that is not
negative for each cell. -/
def validSimpson (xs vlo vhi mlo mhi d4 : Array Float) (a b : Float) : Bool :=
  let n := mlo.size.toUInt64
  if vlo.size.toUInt64 == n + 1 && vhi.size.toUInt64 == n + 1 && d4.size.toUInt64 == n then
    validMesh xs mlo mhi a b &&
      (LeanExe.loop (n + 1) true fun i ok =>
        ok && (finite vlo[i.toNat]! && finite vhi[i.toNat]! && vlo[i.toNat]! ≤ vhi[i.toNat]!)) &&
      LeanExe.loop n true fun i ok => ok && (finite d4[i.toNat]! && 0.0 ≤ d4[i.toNat]!)
  else false

/-- An interval of `(u + 4 v + w)/6` for `u`, `v`, and `w` in `[ul, uh]`, `[vl, vh]`, and
`[wl, wh]`: the interval sum times the interval of `1/6` between its two neighbors in binary64. -/
def cellValue (ul uh vl vh wl wh : Float) : Interval :=
  mul (add (add ⟨0, ul, uh⟩ (mul ⟨0, 4.0, 4.0⟩ ⟨0, vl, vh⟩)) ⟨0, wl, wh⟩)
    ⟨0, 0.16666666666666666, 0.16666666666666669⟩

/-- Whether the values' intervals of the first `n` cells are accepted. -/
def valuesOk (vlo vhi mlo mhi : Array Float) (n : UInt64) : Bool :=
  LeanExe.loop n true fun i ok =>
    ok && (cellValue vlo[i.toNat]! vhi[i.toNat]! mlo[i.toNat]! mhi[i.toNat]! vlo[(i + 1).toNat]!
      vhi[(i + 1).toNat]!).status == 0

/-- An upper bound of `d h⁵ / 2880` for the cell `[x, y]` of width `h`, each operation rounded to
nearest and moved one step up, the last a product by the binary64 number above `1/2880`; status 1
when a value leaves the finite range. -/
def cellError (x y d : Float) : Checked :=
  let h := outSub true y x
  let h2 := outMul true h.value h.value
  let h4 := outMul true h2.value h2.value
  let h5 := outMul true h4.value h.value
  let p := outMul true d h5.value
  let q := outMul true p.value 0.00034722222222222224
  if h.status == 0 && h2.status == 0 && h4.status == 0 && h5.status == 0 && p.status == 0 &&
      q.status == 0 then q
  else ⟨1, 0.0⟩

/-- An upper bound of the sum of the remainders of the first `n` cells, each addition rounded to
nearest and moved one step up, from 0. -/
def errorSum (xs d4 : Array Float) (n : UInt64) : Checked :=
  LeanExe.loop n (⟨0, 0.0⟩ : Checked) fun i s =>
    let q := cellError xs[i.toNat]! xs[(i + 1).toNat]! d4[i.toNat]!
    if s.status == 0 && q.status == 0 then outAdd true s.value q.value else ⟨1, 0.0⟩

/-- An interval of `∫ f` over `[a, b]` for every `f` with `f(xᵢ)` in `[vlo[i], vhi[i]]`, `f(mᵢ)` at
the exact midpoint `mᵢ` of each cell in `[mlo[i], mhi[i]]`, and four derivatives inside each cell
of positive length with `|f⁗| ≤ d4[i]`: the panel integrator's `integratePanels` with the
intervals of `(f(xᵢ) + 4 f(mᵢ) + f(xᵢ₊₁))/6` on the cells, which encloses
`Σᵢ hᵢ (f(xᵢ) + 4 f(mᵢ) + f(xᵢ₊₁))/6`, widened by an upper bound of `Σᵢ d4[i] hᵢ⁵ / 2880`.
Status 1 when a value, the remainder, a width, or the sum leaves the finite range, and status 3 for
invalid input. -/
def integrateSimpson (xs vlo vhi mlo mhi d4 : Array Float) (a b : Float) : Interval :=
  if validSimpson xs vlo vhi mlo mhi d4 a b then
    let n := mlo.size.toUInt64
    let R := errorSum xs d4 n
    if valuesOk vlo vhi mlo mhi n && R.status == 0 then
      widen (integratePanels xs
        (LeanExe.build n fun i => (cellValue vlo[i.toNat]! vhi[i.toNat]! mlo[i.toNat]!
          mhi[i.toNat]! vlo[(i + 1).toNat]! vhi[(i + 1).toNat]!).lo)
        (LeanExe.build n fun i => (cellValue vlo[i.toNat]! vhi[i.toNat]! mlo[i.toNat]!
          mhi[i.toNat]! vlo[(i + 1).toNat]! vhi[(i + 1).toNat]!).hi) a b) R.value
    else ⟨1, 0.0, 0.0⟩
  else ⟨3, 0.0, 0.0⟩

/-! ### A polynomial integrand -/

/-- `(k + 1)(k + 2)(k + 3)(k + 4)` as a binary64 number, exact for `k < 2^12`. -/
def rise4 (k : UInt64) : Float := ((k + 1) * (k + 2) * (k + 3) * (k + 4)).toFloat

/-- An interval of the fourth derivative of `Σₖ c[k] xᵏ` on `X`: the interval Horner rule on the
intervals of its coefficients `c[k + 4] (k + 1)(k + 2)(k + 3)(k + 4)`, and the point 0 for fewer
than five coefficients. -/
def hornerD4 (c : Array Float) (X : Interval) : Interval :=
  let n := c.size.toUInt64
  if n ≤ 4 then ⟨0, 0.0, 0.0⟩
  else
    let m := n - 4
    LeanExe.loop (m - 1)
      (mul ⟨0, c[(m - 1 + 4).toNat]!, c[(m - 1 + 4).toNat]!⟩ ⟨0, rise4 (m - 1), rise4 (m - 1)⟩)
      fun i p => add (mul X p)
        (mul ⟨0, c[(m - 2 - i + 4).toNat]!, c[(m - 2 - i + 4).toNat]!⟩
          ⟨0, rise4 (m - 2 - i), rise4 (m - 2 - i)⟩)

/-- An interval of the exact midpoint `(x + y)/2`. -/
def midI (x y : Float) : Interval := mul (add ⟨0, x, x⟩ ⟨0, y, y⟩) ⟨0, 0.5, 0.5⟩

/-- An interval of `|p⁗|` on `[x, y]`, whose upper end bounds `|p⁗|` there. -/
def d4Bound (c : Array Float) (x y : Float) : Interval := abs (hornerD4 c ⟨0, x, y⟩)

/-- Whether the polynomial's intervals at the `n + 1` points, on the `n` midpoints' intervals, and
of `|p⁗|` on the `n` cells are accepted. -/
def polyOk (c xs : Array Float) (n : UInt64) : Bool :=
  (LeanExe.loop (n + 1) true fun i ok =>
    ok && (hornerI c ⟨0, xs[i.toNat]!, xs[i.toNat]!⟩).status == 0) &&
  LeanExe.loop n true fun i ok =>
    ok && ((hornerI c (midI xs[i.toNat]! xs[(i + 1).toNat]!)).status == 0 &&
      (d4Bound c xs[i.toNat]! xs[(i + 1).toNat]!).status == 0)

/-- An interval of `∫ p` over `[a, b]` for the polynomial `p(x) = Σₖ c[k] xᵏ` of at most `2^12`
coefficients: `integrateSimpson` on the mesh `xs` with the intervals of `p` at the points and on
intervals of the exact midpoints, and the upper ends of the intervals of `|p⁗|` on the cells.
Status 1 when one of these intervals or the integral is not certified, and status 3 for invalid
input. -/
def simpsonPolynomial (c xs : Array Float) (a b : Float) : Interval :=
  if validNodes xs a b && coeffsFinite c && c.size.toUInt64 ≤ 4096 then
    let n := xs.size.toUInt64 - 1
    if polyOk c xs n then
      integrateSimpson xs
        (LeanExe.build (n + 1) fun i => (hornerI c ⟨0, xs[i.toNat]!, xs[i.toNat]!⟩).lo)
        (LeanExe.build (n + 1) fun i => (hornerI c ⟨0, xs[i.toNat]!, xs[i.toNat]!⟩).hi)
        (LeanExe.build n fun i => (hornerI c (midI xs[i.toNat]! xs[(i + 1).toNat]!)).lo)
        (LeanExe.build n fun i => (hornerI c (midI xs[i.toNat]! xs[(i + 1).toNat]!)).hi)
        (LeanExe.build n fun i => (d4Bound c xs[i.toNat]! xs[(i + 1).toNat]!).hi) a b
    else ⟨1, 0.0, 0.0⟩
  else ⟨3, 0.0, 0.0⟩

end Library.Numerics.Integration.Simpson
