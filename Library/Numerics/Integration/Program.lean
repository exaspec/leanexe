module

public import Library.Numerics.LinearAlgebra.Interval.Contraction.Program
public import Library.Numerics.Polynomial.Program

@[expose] public section

/-!
A validated panel integrator.  A mesh is an array `xs` of binary64 points from `a` to `b` in
nondecreasing order, and cell `i` is `[xs[i], xs[i+1]]`.  Given intervals `[flo[i], fhi[i]]` of the
integrand on the cells, `integratePanels` encloses the integral over `[a, b]` by the sum of the
cells' widths times their intervals: the weighted sum of the quadrature contractions,
`weightedSum`, with the widths' intervals as weights and the remainder 0.  A cell of length 0 gets
the width 0.
`integratePolynomial` computes the intervals of a polynomial integrand on the cells by the
polynomial library's interval Horner rule and passes them to `integratePanels`.  The results are
intervals of the library with status 0 when accepted, 1 when a rounded value or an outward step
leaves the finite range, and 3 for invalid input.
-/

namespace Library.Numerics.Integration

open Library.Numerics.Bounds Library.Numerics.Interval Library.Numerics.Polynomial
open Library.Numerics.LinearAlgebra.Interval.Contraction (weightedSum)

/-- Whether `xs` is a mesh of `[a, b]`: at least one point, `a`, `b`, and every point finite, the
first point equal to `a`, the last equal to `b`, and each point at most the next. -/
def validNodes (xs : Array Float) (a b : Float) : Bool :=
  let m := xs.size.toUInt64
  if m == 0 then false
  else
    finite a && finite b && finite xs[(0 : UInt64).toNat]! && xs[(0 : UInt64).toNat]! == a &&
      xs[(m - 1).toNat]! == b &&
      LeanExe.loop (m - 1) true fun i ok =>
        ok && (finite xs[(i + 1).toNat]! && xs[i.toNat]! ≤ xs[(i + 1).toNat]!)

/-- Whether `xs` is a mesh of `[a, b]` with `flo.size` cells and `flo` and `fhi` hold a finite,
ordered interval for each cell. -/
def validMesh (xs flo fhi : Array Float) (a b : Float) : Bool :=
  let n := flo.size.toUInt64
  if xs.size.toUInt64 == n + 1 && fhi.size.toUInt64 == n then
    validNodes xs a b && LeanExe.loop n true fun i ok =>
      ok && (finite flo[i.toNat]! && finite fhi[i.toNat]! && flo[i.toNat]! ≤ fhi[i.toNat]!)
  else false

/-- An interval of the width `y - x` of the cell `[x, y]`: the point 0 when `x == y`, and otherwise
the library's outward difference of the points. -/
def cellWidth (x y : Float) : Interval :=
  if x == y then ⟨0, 0.0, 0.0⟩ else sub ⟨0, y, y⟩ ⟨0, x, x⟩

/-- Whether the width intervals of the first `n` cells are accepted. -/
def widthsOk (xs : Array Float) (n : UInt64) : Bool :=
  LeanExe.loop n true fun i ok => ok && (cellWidth xs[i.toNat]! xs[(i + 1).toNat]!).status == 0

/-- An interval of `∫ f` over `[a, b]` for every integrand `f` that lies in `[flo[i], fhi[i]]` on
each cell of positive length: the weighted sum of the widths' intervals and the cells' intervals,
status 1 when a width or the sum leaves the finite range, and status 3 for invalid input. -/
def integratePanels (xs flo fhi : Array Float) (a b : Float) : Interval :=
  if validMesh xs flo fhi a b then
    let n := flo.size.toUInt64
    if widthsOk xs n then
      weightedSum (LeanExe.build n fun i => (cellWidth xs[i.toNat]! xs[(i + 1).toNat]!).lo)
        (LeanExe.build n fun i => (cellWidth xs[i.toNat]! xs[(i + 1).toNat]!).hi) flo fhi 0.0
    else ⟨1, 0.0, 0.0⟩
  else ⟨3, 0.0, 0.0⟩

/-- Whether every coefficient is finite. -/
def coeffsFinite (c : Array Float) : Bool :=
  LeanExe.loop c.size.toUInt64 true fun i ok => ok && finite c[i.toNat]!

/-- An interval of the values of the polynomial `Σₖ c[k] x^k` on `[x, y]`: the polynomial
library's `hornerI` on the cell. -/
def polyCell (c : Array Float) (x y : Float) : Interval :=
  hornerI c ⟨0, x, y⟩

/-- Whether the intervals of the polynomial on the first `n` cells are accepted. -/
def cellsOk (c xs : Array Float) (n : UInt64) : Bool :=
  LeanExe.loop n true fun i ok => ok && (polyCell c xs[i.toNat]! xs[(i + 1).toNat]!).status == 0

/-- An interval of `∫ p` over `[a, b]` for the polynomial `p(x) = Σₖ c[k] x^k`: `integratePanels`
on the mesh `xs` with the intervals of `p` on the cells that `polyCell` computes, status 1 when a
cell's interval or the integral is not certified, and status 3 for invalid input. -/
def integratePolynomial (c xs : Array Float) (a b : Float) : Interval :=
  if validNodes xs a b && coeffsFinite c then
    let n := xs.size.toUInt64 - 1
    if cellsOk c xs n then
      integratePanels xs (LeanExe.build n fun i => (polyCell c xs[i.toNat]! xs[(i + 1).toNat]!).lo)
        (LeanExe.build n fun i => (polyCell c xs[i.toNat]! xs[(i + 1).toNat]!).hi) a b
    else ⟨1, 0.0, 0.0⟩
  else ⟨3, 0.0, 0.0⟩

/-- An upper bound of `m ((t - x)^2 + (y - t)^2) / 2`, the remainder of the rule that samples a cell
`[x, y]` at `t` for an integrand with Lipschitz constant `m` on the cell, each operation rounded to
nearest and moved one step up; status 1 when a value leaves the finite range.  At the midpoint
`t = (x + y) / 2` the bounded quantity is `m (y - x)^2 / 4`. -/
def cellRemainder (x y t m : Float) : Checked :=
  let d1 := outSub true t x
  let d2 := outSub true y t
  let s1 := outMul true d1.value d1.value
  let s2 := outMul true d2.value d2.value
  let s := outAdd true s1.value s2.value
  let p := outMul true m s.value
  let q := outMul true p.value 0.5
  if d1.status == 0 && d2.status == 0 && s1.status == 0 && s2.status == 0 && s.status == 0 &&
      p.status == 0 && q.status == 0 then q
  else ⟨1, 0.0⟩

/-- An upper bound of the sum of the remainders of the first `n` cells, each addition rounded to
nearest and moved one step up, from 0. -/
def remainderSum (xs ts lip : Array Float) (n : UInt64) : Checked :=
  LeanExe.loop n (⟨0, 0.0⟩ : Checked) fun i s =>
    let q := cellRemainder xs[i.toNat]! xs[(i + 1).toNat]! ts[i.toNat]! lip[i.toNat]!
    if s.status == 0 && q.status == 0 then outAdd true s.value q.value else ⟨1, 0.0⟩

/-- Whether `xs`, `flo`, and `fhi` are valid input of `integratePanels` and `ts` and `lip` hold, for
each cell, a finite sample point in the cell and a finite Lipschitz constant that is not
negative. -/
def validMidpoint (xs ts flo fhi lip : Array Float) (a b : Float) : Bool :=
  let n := flo.size.toUInt64
  if ts.size.toUInt64 == n && lip.size.toUInt64 == n then
    validMesh xs flo fhi a b && LeanExe.loop n true fun i ok =>
      ok && (finite ts[i.toNat]! && xs[i.toNat]! ≤ ts[i.toNat]! &&
        ts[i.toNat]! ≤ xs[(i + 1).toNat]! && finite lip[i.toNat]! && 0.0 ≤ lip[i.toNat]!)
  else false

/-- An interval of `∫ f` over `[a, b]` for every integrand `f` with `f(ts[i])` in
`[flo[i], fhi[i]]` and the Lipschitz constant `lip[i]` on each cell of positive length: the weighted
sum of the widths' intervals and the intervals `[flo[i], fhi[i]]`, widened by an upper bound of the sum
of the cells' remainders.  At midpoints this is the midpoint rule with the
remainder `Σᵢ lip[i] hᵢ² / 4`.  Status 1 when a width, the remainder, or the sum leaves the finite
range, and status 3 for invalid input. -/
def integrateMidpoint (xs ts flo fhi lip : Array Float) (a b : Float) : Interval :=
  if validMidpoint xs ts flo fhi lip a b then
    let n := flo.size.toUInt64
    let R := remainderSum xs ts lip n
    if widthsOk xs n && R.status == 0 then
      weightedSum (LeanExe.build n fun i => (cellWidth xs[i.toNat]! xs[(i + 1).toNat]!).lo)
        (LeanExe.build n fun i => (cellWidth xs[i.toNat]! xs[(i + 1).toNat]!).hi) flo fhi R.value
    else ⟨1, 0.0, 0.0⟩
  else ⟨3, 0.0, 0.0⟩

end Library.Numerics.Integration
