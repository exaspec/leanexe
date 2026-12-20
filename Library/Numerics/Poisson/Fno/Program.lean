module

public import Library.Numerics.Fourier.Fno.Program
public import Library.Numerics.Fourier.Layer.Program
public import Library.Numerics.Poisson.Checker.Program

@[expose] public section

/-!
A checker of the small Fourier neural operator of the Fourier network family as a solution operator
of the Dirichlet problem `-u'' = a` on `(0, L)` with `u(0) = g₀` and `u(L) = g₁`.  The input is the
network family's: a mesh of `[0, L]`, the period `L`, the jets of the forcing `a` on the cells as
the network's one input channel, and the network's layers and parameters, followed by the boundary
values and a tolerance.  The checker runs the network family's `fno`, whose output jet on each cell
encloses the prediction `v` with its first two derivatives.  On cell `i` the residual `-v'' - a`
lies in `-V'' - A` for the output's second-derivative interval `V''` and the input's value interval
`A`, and the cell family's `slope` of that interval bounds `|-v'' - a|` on the cell.  The boundary
errors come from the value intervals of the first and the last cell, which a mesh that repeats its
end points makes the point cells `[0, 0]` and `[L, L]`.  The bound `δ + L² ε / 8` and the verdict
come from the polynomial checker's `finish`.  The statuses are the Poisson checkers': 0 for a bound
at most the tolerance, 1 for invalid input, 2 for a bound above the tolerance, and 3 when `fno` or
an interval rejects.
-/

namespace Library.Numerics.Poisson.Fno

open Library.Numerics.Bounds Library.Numerics.Interval Library.Numerics.Interval.Jets
open Library.Numerics.Fourier.Fno (validFno fnoWith)
open Library.Numerics.Poisson.Checker (Report finish)
open Library.Numerics.Interval.Cells (slope)

/-- The interval `[lo[i], hi[i]]`. -/
def cellI (lo hi : Array Float) (i : UInt64) : Interval := ⟨0, lo[i.toNat]!, hi[i.toNat]!⟩

/-- A bound on `|-v'' - a|` on cell `i`: the `slope` of `-V'' - A`, or -1 when that interval is
rejected. -/
def cellResidual (alo ahi d2lo d2hi : Array Float) (i : UInt64) : Float :=
  slope (sub (neg (cellI d2lo d2hi i)) (cellI alo ahi i))

/-- The largest `cellResidual` over the first `n` cells, with a flag that every cell's bound was
accepted. -/
def residualMax (alo ahi d2lo d2hi : Array Float) (n : UInt64) : Bool × Float :=
  LeanExe.loop n (true, 0.0) fun i acc =>
    let s := cellResidual alo ahi d2lo d2hi i
    (acc.1 && 0.0 ≤ s, fmax acc.2 s)

/-- A bound on `|v(t) - g|` for every `t` of cell `i` from the cell's value interval, or -1 when
the interval of the difference is rejected. -/
def endGap (vlo vhi : Array Float) (i : UInt64) (g : Float) : Float :=
  slope (sub (cellI vlo vhi i) (point g))

/-- The input check: the network family's `validFno`, one input and one output channel, and finite
boundary values and tolerance. -/
def poissonFnoOk (xs : Array Float) (L : Float) (vlo vhi d1lo d1hi d2lo d2hi : Array Float)
    (kinds widths modes : Array UInt64) (P : Array Float) (g₀ g₁ tol : Float) : Bool :=
  if validFno xs L vlo vhi d1lo d1hi d2lo d2hi kinds widths modes P then
    widths[(0 : UInt64).toNat]! == 1 && widths[kinds.size.toUInt64.toNat]! == 1 && finite g₀ &&
      finite g₁ && finite tol
  else false

/-- The checker with the trigonometric tables `inv` and `half` as parameters.  It runs the network
on the forcing's jets through the network family's `fnoWith`, bounds the residual over every cell
and the boundary errors on the end cells, and returns `finish`; status 1 for invalid input and 3
when the network or an interval rejects. -/
def fnoPoissonCheckWith (inv half : Array UInt64) (xs : Array Float) (L : Float)
    (vlo vhi d1lo d1hi d2lo d2hi : Array Float) (kinds widths modes : Array UInt64)
    (P : Array Float) (g₀ g₁ tol : Float) : Report :=
  if poissonFnoOk xs L vlo vhi d1lo d1hi d2lo d2hi kinds widths modes P g₀ g₁ tol then
    let r := fnoWith inv half xs L vlo vhi d1lo d1hi d2lo d2hi kinds widths modes P
    if r.status == 0 then
      let n := xs.size.toUInt64 - 1
      let e := residualMax vlo vhi r.d2lo r.d2hi n
      let b₀ := endGap r.vlo r.vhi 0 g₀
      let b₁ := endGap r.vlo r.vhi (n - 1) g₁
      if e.1 && 0.0 ≤ b₀ && 0.0 ≤ b₁ then finish L tol e.2 (fmax b₀ b₁) else ⟨3, 0.0, 0.0, 0.0⟩
    else ⟨3, 0.0, 0.0, 0.0⟩
  else ⟨1, 0.0, 0.0, 0.0⟩

/-- The checker with Trig's tables, whose network is the network family's `fno`. -/
def fnoPoissonCheck (xs : Array Float) (L : Float) (vlo vhi d1lo d1hi d2lo d2hi : Array Float)
    (kinds widths modes : Array UInt64) (P : Array Float) (g₀ g₁ tol : Float) : Report :=
  fnoPoissonCheckWith Library.Numerics.Float64.Trig.invPi Library.Numerics.Float64.Trig.halfPi xs
    L vlo vhi d1lo d1hi d2lo d2hi kinds widths modes P g₀ g₁ tol

end Library.Numerics.Poisson.Fno
