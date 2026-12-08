module

public import Library.Numerics.Interval.Jets.Program
public import Library.Numerics.Interval.Jets.Layer
public import Library.Numerics.Poisson.Checker.Program

@[expose] public section

/-!
A checker of tanh networks with one hidden layer, `v(t) = d + Σⱼ cⱼ tanh(wⱼ t + bⱼ)`, as candidates
for the Dirichlet problem `-u'' = a` on `(0, L)` with `u(0) = g₀` and `u(L) = g₁`, where `a` is a
polynomial.  The parameters are binary64 words in the parallel arrays `c`, `w`, and `b` and the word
`d`.  On each cell `X = [x_i, x_{i+1}]` of the mesh the checker computes the jet of `v`, intervals
of `v`, `v'`, and `v''` on the cell, with the jet family's `jetConst`, `jetMul`, `jetAdd`, and
`jetTanh`, starting from the jet `(X, 1, 0)` of the identity.  The residual `-v'' - a` lies in
`-V'' - A` for the second-derivative interval `V''` of the jet and the interval `A` of `a` on the
cell from the polynomial family's `hornerI`, and the cell family's `slope` of that interval bounds
`|-v'' - a|` on the cell.  The boundary errors come from the value intervals of the jets on the
point cells `[0, 0]` and `[L, L]`, and the bound `δ + L² ε / 8` from the one-dimensional checker's
`finish`.  The statuses are those of the one-dimensional checker: 0 for a bound at most the
tolerance, 1 for invalid input, 2 for a bound above the tolerance, and 3 when an interval is
rejected.
-/

namespace Library.Numerics.Poisson.Network

open Library.Numerics.Bounds Library.Numerics.Interval Library.Numerics.Interval.Jets
open Library.Numerics.Poisson.Checker (Report finish coeffsOk meshOk)
open Library.Numerics.Interval.Cells (slope)

/-- The jet of the identity on `X`: the value interval `X`, the first derivative 1, and the second
derivative 0. -/
def idJet (X : Interval) : Jet2 := ⟨X, point 1.0, point 0.0⟩

/-- The jet of `t ↦ c tanh(w t + b)` from the jet `T` of the identity. -/
def neuronJet (c w b : Float) (T : Jet2) : Jet2 :=
  jetMul (jetConst c) (jetTanh (jetAdd (jetMul (jetConst w) T) (jetConst b)))

/-- The jet of `t ↦ d + Σⱼ cⱼ tanh(wⱼ t + bⱼ)` on `X`, the neurons added in the order of the
arrays. -/
def netJet (c w b : Array Float) (d : Float) (X : Interval) : Jet2 :=
  LeanExe.loop c.size.toUInt64 (jetConst d) fun j acc =>
    jetAdd acc (neuronJet c[j.toNat]! w[j.toNat]! b[j.toNat]! (idJet X))

/-- A bound on `|-v'' - a|` over `X`, the `slope` of `-V'' - A`, or -1 when an interval of the jet
or the residual is rejected. -/
def cellResidual (a c w b : Array Float) (d : Float) (X : Interval) : Float :=
  let V := netJet c w b d X
  if jetAccepted V then slope (sub (neg V.d2) (Library.Numerics.Polynomial.hornerI a X)) else -1.0

/-- A bound on `|v(t) - g|` from the value interval of the jet on the point cell `[t, t]`, or -1
when an interval is rejected. -/
def endGap (c w b : Array Float) (d t g : Float) : Float :=
  let V := netJet c w b d (point t)
  if jetAccepted V then slope (sub V.val (point g)) else -1.0

/-- The largest `cellResidual` over the cells of the mesh, with a flag that every cell's bound was
accepted. -/
def residualBound (a c w b : Array Float) (d : Float) (x : Array Float) : Bool × Float :=
  LeanExe.loop (x.size.toUInt64 - 1) (true, 0.0) fun i acc =>
    let s := cellResidual a c w b d (make x[i.toNat]! x[(i + 1).toNat]!)
    (acc.1 && 0.0 ≤ s, fmax acc.2 s)

/-- The input check: finite `L > 0`, finite boundary values, tolerance, and `d`, finite coefficients
and parameters, arrays `w` and `b` of the length of `c`, and a mesh of `[0, L]`. -/
def netInputOk (a c w b : Array Float) (d : Float) (x : Array Float) (L g₀ g₁ tol : Float) :
    Bool :=
  finite L && 0.0 < L && finite g₀ && finite g₁ && finite tol && finite d && coeffsOk a &&
    coeffsOk c && coeffsOk w && coeffsOk b && w.size.toUInt64 == c.size.toUInt64 &&
    b.size.toUInt64 == c.size.toUInt64 && meshOk x L

/-- The checker.  It bounds the residual over every cell by the jets of the network, bounds the
boundary errors by the jets at 0 and `L`, and returns `finish`; status 1 for invalid input and 3
when an interval is rejected. -/
def poissonNetCheck (a c w b x : Array Float) (d L g₀ g₁ tol : Float) : Report :=
  if netInputOk a c w b d x L g₀ g₁ tol then
    let e := residualBound a c w b d x
    let d0 := endGap c w b d 0.0 g₀
    let d1 := endGap c w b d L g₁
    if e.1 && 0.0 ≤ d0 && 0.0 ≤ d1 then finish L tol e.2 (fmax d0 d1) else ⟨3, 0.0, 0.0, 0.0⟩
  else ⟨1, 0.0, 0.0, 0.0⟩

end Library.Numerics.Poisson.Network
