module

public import Library.Numerics.Interval.Cells.Program
public import Library.Numerics.Polynomial.Program

@[expose] public section

/-!
A checker of polynomial candidates for the Dirichlet problem `-u'' = a` on `(0, L)` with
`u(0) = g₀` and `u(L) = g₁`, where `a` is a polynomial.  An array `c` of coefficients holds `c[i]`,
the coefficient of `t^i`, and the empty array is the zero polynomial.  The checker encloses the
coefficients of the residual `r = -v'' - a` of the candidate `v`, evaluates `r` at each node of the
mesh `x` and `r'` over each cell from them by Horner's rule in interval arithmetic, bounds `|r|` on
`[x₀, xₙ] = [0, L]` with the cell family's `regionBound`, bounds the boundary errors, and returns
`δ + L² ε / 8` rounded upward.  Its status is 0 when that bound is at most the tolerance, 1 for
invalid input, 2 when the bound exceeds the tolerance, and 3 when an outward-rounded step
overflows.
-/

namespace Library.Numerics.Poisson.Checker

open Library.Numerics.Bounds Library.Numerics.Interval Library.Numerics.Interval.Cells

/-- The result of `poissonCheck`: a status, the bound on `|v - u|`, the bound `ε` on the residual,
and the bound `δ` on the boundary errors. -/
structure Report where
  status : UInt64
  bound : Float
  residual : Float
  boundary : Float
  deriving Inhabited

/-- An interval of the coefficient of `tᵏ` in the residual `-v'' - a`, which is
`-((k + 2) (k + 1) v[k + 2] + a[k])`, with a coefficient past the end of its array taken as 0.  The
factor `(k + 2) (k + 1)` is the interval product of two exact conversions. -/
def residualCoeff (a v : Array Float) (k : UInt64) : Interval :=
  let w := if k + 2 < v.size.toUInt64 then v[(k + 2).toNat]! else 0.0
  let c := if k < a.size.toUInt64 then a[k.toNat]! else 0.0
  neg (add (mul (mul (point (k + 2).toFloat) (point (k + 1).toFloat)) (point w)) (point c))

/-- The number of coefficients of the residual: the larger of `a.size` and `v.size - 2`. -/
def residualSize (a v : Array Float) : UInt64 :=
  if a.size.toUInt64 + 2 < v.size.toUInt64 then v.size.toUInt64 - 2 else a.size.toUInt64

/-- Intervals of `p(t)` and `p'(t)` on `X` for a polynomial `p` whose coefficient of `tⁱ` lies in
`c[i]`, by the paired recurrence of Horner's rule; rejected when `X` is rejected. -/
def hornerC (c : Array Interval) (X : Interval) : Interval × Interval :=
  let n := c.size.toUInt64
  if X.status == 0 then
    if n == 0 then (point 0.0, point 0.0)
    else LeanExe.loop (n - 1) (c[(n - 1).toNat]!, point 0.0) fun i s =>
      (add (mul X s.1) c[(n - 2 - i).toNat]!, add (mul X s.2) s.1)
  else (rejected, rejected)

/-- An interval of the residual at the point `t`, from the intervals `R` of its coefficients. -/
def nodeI (R : Array Interval) (t : Float) : Interval :=
  (hornerC R (point t)).1

/-- A bound on `|r'|` over `[l, r]` for the residual `r` with coefficient intervals `R`, or -1 when
the interval of `r'` there is rejected. -/
def slopeOn (R : Array Interval) (l r : Float) : Float :=
  slope (hornerC R (make l r)).2

/-- A bound on `|v(t) - g|` from the polynomial family's interval Horner, or -1 when its interval
is rejected. -/
def gap (v : Array Float) (t g : Float) : Float :=
  slope (sub (Library.Numerics.Polynomial.hornerI v (point t)) (point g))

/-- Every coefficient is finite. -/
def coeffsOk (a : Array Float) : Bool :=
  LeanExe.loop a.size.toUInt64 true fun i ok => ok && finite a[i.toNat]!

/-- At least two nodes, all finite and nondecreasing, the first equal to 0 and the last to `L`.
The test of the size comes first in its own `if`, since the compiled code evaluates both operands
of `&&` and the loop over `n - 1` cells would otherwise run `2^64 - 1` steps on an empty mesh. -/
def meshOk (x : Array Float) (L : Float) : Bool :=
  let n := x.size.toUInt64
  if 2 ≤ n then
    finite x[(0 : UInt64).toNat]! && x[(0 : UInt64).toNat]! == 0.0 && x[(n - 1).toNat]! == L &&
      LeanExe.loop (n - 1) true fun i ok =>
        ok && (finite x[(i + 1).toNat]! && x[i.toNat]! ≤ x[(i + 1).toNat]!)
  else false

/-- The input check: finite `L > 0`, finite boundary values and tolerance, finite coefficients,
and a mesh of `[0, L]`. -/
def inputOk (a v x : Array Float) (L g₀ g₁ tol : Float) : Bool :=
  finite L && 0.0 < L && finite g₀ && finite g₁ && finite tol && coeffsOk a && coeffsOk v &&
    meshOk x L

/-- The bound `δ + L² ε / 8` from `ε` and `δ`, rounded upward, with the tolerance's verdict.  The
product multiplies `ε / 8` by `L` twice: a small `ε` keeps it finite where `L L` alone would
overflow, and for `L ≥ 1` no partial product overflows unless the final one does. -/
def finish (L tol eps delta : Float) : Report :=
  let p1 := outMul true eps 0.125
  let p2 := outMul true p1.value L
  let p3 := outMul true p2.value L
  let b := outAdd true delta p3.value
  if p1.status == 0 && p2.status == 0 && p3.status == 0 && b.status == 0 then
    if b.value ≤ tol then ⟨0, b.value, eps, delta⟩ else ⟨2, b.value, eps, delta⟩
  else ⟨3, 0.0, 0.0, 0.0⟩

/-- The checker.  It encloses the residual at every node and its derivative over every cell,
bounds `|r|` on `[0, L]` with `regionBound`, bounds the boundary errors at 0 and `L`, and returns
`finish`; status 1 for invalid input and 3 when a step overflows. -/
def poissonCheck (a v x : Array Float) (L g₀ g₁ tol : Float) : Report :=
  if inputOk a v x L g₀ g₁ tol then
    let n := x.size.toUInt64 - 1
    let R := LeanExe.build (residualSize a v) fun k => residualCoeff a v k
    let nodes := LeanExe.build n fun i => nodeI R x[i.toNat]!
    let ms := LeanExe.build n fun i => slopeOn R x[i.toNat]! x[(i + 1).toNat]!
    if LeanExe.loop n true fun i ok =>
        ok && (nodes[i.toNat]!.status == 0 && 0.0 ≤ ms[i.toNat]!) then
      let lo := LeanExe.build n fun i => nodes[i.toNat]!.lo
      let hi := LeanExe.build n fun i => nodes[i.toNat]!.hi
      let e := regionBound x lo hi ms x[(0 : UInt64).toNat]! x[n.toNat]!
      let d0 := gap v 0.0 g₀
      let d1 := gap v L g₁
      if e.status == 0 && 0.0 ≤ d0 && 0.0 ≤ d1 then
        finish L tol (slope ⟨0, e.lo, e.hi⟩) (fmax d0 d1)
      else ⟨3, 0.0, 0.0, 0.0⟩
    else ⟨3, 0.0, 0.0, 0.0⟩
  else ⟨1, 0.0, 0.0, 0.0⟩

end Library.Numerics.Poisson.Checker
