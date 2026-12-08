module

public import Library.Numerics.Poisson.Checker.Program
public import Library.Numerics.Interval.Functions

@[expose] public section

/-!
A checker of polynomial candidates for the periodic Helmholtz problem `-u'' - κ² u = a` on
`(0, L)` with `u(0) = u(L)` and `u'(0) = u'(L)`, where the forcing `a` is a polynomial.  The checker
first encloses `sin(κ L / 2)` with the interval library's `sinI` and returns status 4 when the
enclosure does not exclude 0, since at a resonance the problem has no unique solution.  Otherwise
it encloses the coefficients of the residual `r = -v'' - κ² v - a` of the candidate `v`, bounds
`|r|` on `[0, L]` by the cells of the Poisson checker and the cell family's `regionBound`
(`residualBound`), bounds the jumps `|v(0) - v(L)|` and `|v'(0) - v'(L)|` (`jumps`), and rounds
upward the stability bound `g ((L ε + δ₁) / κ + δ₀)` with the gain `g ≥ 1 / (2 |sin(κ L / 2)|)`
(`finishH`).  The report states the residual bound `ε`, the two jumps, and the gain separately from
the bound, so that a small residual with a large bound shows the amplification near a resonance.
Statuses: 0 for a bound at most the tolerance, 1 for invalid input, 2 for a bound above the
tolerance, 3 when an interval of the residual, of the jumps, or of the final step is rejected, and
4 when the enclosure of `sin(κ L / 2)` is rejected or contains 0, as for `κ L / 2` too close to a
multiple of `π`.
-/

namespace Library.Numerics.Helmholtz.Checker

open Library.Numerics.Bounds Library.Numerics.Interval Library.Numerics.Interval.Cells
open Library.Numerics.Float64
open Library.Numerics.Poisson.Checker (hornerC nodeI slopeOn coeffsOk meshOk)

/-- A report: the status, the bound on `|v - u|`, the residual bound `ε`, the jump bounds `δ₀` and
`δ₁`, and the gain `g ≥ 1 / (2 |sin(κ L / 2)|)`, the coefficient of `δ₀` in the bound; the
coefficients of `ε` and `δ₁` are `g L / κ` and `g / κ`. -/
structure HReport where
  status : UInt64
  bound : Float
  residual : Float
  jump0 : Float
  jump1 : Float
  gain : Float

/-- An interval of the residual's coefficient of `tᵏ`,
`-((k + 2)(k + 1) v_{k+2} + κ² v_k + a_k)`, with `K2` an interval of `κ²`. -/
def helmCoeff (a v : Array Float) (K2 : Interval) (k : UInt64) : Interval :=
  let w := if k + 2 < v.size.toUInt64 then v[(k + 2).toNat]! else 0.0
  let y := if k < v.size.toUInt64 then v[k.toNat]! else 0.0
  let c := if k < a.size.toUInt64 then a[k.toNat]! else 0.0
  neg (add (add (mul (mul (point (k + 2).toFloat) (point (k + 1).toFloat)) (point w))
    (mul K2 (point y))) (point c))

/-- The number of the residual's coefficients, the larger of `a.size` and `v.size`. -/
def helmSize (a v : Array Float) : UInt64 :=
  if a.size.toUInt64 < v.size.toUInt64 then v.size.toUInt64 else a.size.toUInt64

/-- A bound on `|p|` over `[x₀, xₙ]` for the polynomial whose coefficient intervals are `R`: the
slope bound of the cell family's `regionBound` over the cells of the mesh, or -1 when a cell or the
region is rejected. -/
def residualBound (R : Array Interval) (x : Array Float) : Float :=
  let n := x.size.toUInt64 - 1
  let nodes := LeanExe.build n fun i => nodeI R x[i.toNat]!
  let ms := LeanExe.build n fun i => slopeOn R x[i.toNat]! x[(i + 1).toNat]!
  if LeanExe.loop n true fun i ok =>
      ok && (nodes[i.toNat]!.status == 0 && 0.0 ≤ ms[i.toNat]!) then
    let lo := LeanExe.build n fun i => nodes[i.toNat]!.lo
    let hi := LeanExe.build n fun i => nodes[i.toNat]!.hi
    let e := regionBound x lo hi ms x[(0 : UInt64).toNat]! x[n.toNat]!
    if e.status == 0 then slope ⟨0, e.lo, e.hi⟩ else -1.0
  else -1.0

/-- Bounds on `|v(0) - v(L)|` and `|v'(0) - v'(L)|`, each -1 when its interval is rejected. -/
def jumps (v : Array Float) (L : Float) : Float × Float :=
  let P := LeanExe.build v.size.toUInt64 fun k => point v[k.toNat]!
  let e0 := hornerC P (point 0.0)
  let e1 := hornerC P (point L)
  (slope (sub e0.1 e1.1), slope (sub e0.2 e1.2))

/-- A positive lower bound on `|sin(κ L / 2)|` from an enclosure of `sin(κ L / 2)` that excludes
0, or -1 when the enclosure is rejected or contains 0; `inv` and `half` are the tables of `sinI`. -/
def sinGap (inv half : Array UInt64) (κ L : Float) : Float :=
  let S := sinI inv half (mul (mul (point κ) (point L)) (point 0.5))
  if S.status == 0 then
    if 0.0 < S.lo then S.lo
    else if S.hi < 0.0 then -S.hi
    else -1.0
  else -1.0

/-- The gain `g = 0.5 / sg` and the bound `g ((L ε + δ₁) / κ + δ₀)`, each step rounded upward, with
the verdict against the tolerance; status 3 when a step overflows. -/
def finishH (κ L tol eps d0 d1 sg : Float) : HReport :=
  let g := outDiv true 0.5 sg
  let t1 := outMul true L eps
  let t2 := outAdd true t1.value d1
  let t3 := outDiv true t2.value κ
  let t4 := outAdd true t3.value d0
  let b := outMul true g.value t4.value
  if g.status == 0 && t1.status == 0 && t2.status == 0 && t3.status == 0 && t4.status == 0 &&
      b.status == 0 then
    if b.value ≤ tol then ⟨0, b.value, eps, d0, d1, g.value⟩
    else ⟨2, b.value, eps, d0, d1, g.value⟩
  else ⟨3, 0.0, 0.0, 0.0, 0.0, 0.0⟩

/-- The input check: finite `κ > 0` and `L > 0`, a finite tolerance, finite coefficients, and a
mesh of `[0, L]`. -/
def inputOkH (a v x : Array Float) (κ L tol : Float) : Bool :=
  finite κ && 0.0 < κ && finite L && 0.0 < L && finite tol && coeffsOk a && coeffsOk v &&
    meshOk x L

/-- The checker, with the tables of `sinI`. -/
def helmholtzCheckWith (inv half : Array UInt64) (a v x : Array Float) (κ L tol : Float) :
    HReport :=
  if inputOkH a v x κ L tol then
    let sg := sinGap inv half κ L
    if 0.0 < sg then
      let R := LeanExe.build (helmSize a v) fun k => helmCoeff a v (mul (point κ) (point κ)) k
      let eps := residualBound R x
      let j := jumps v L
      if 0.0 ≤ eps && 0.0 ≤ j.1 && 0.0 ≤ j.2 then finishH κ L tol eps j.1 j.2 sg
      else ⟨3, 0.0, 0.0, 0.0, 0.0, 0.0⟩
    else ⟨4, 0.0, 0.0, 0.0, 0.0, 0.0⟩
  else ⟨1, 0.0, 0.0, 0.0, 0.0, 0.0⟩

/-- The checker with the library's tables of `2/π` and `π/2`. -/
def helmholtzCheck (a v x : Array Float) (κ L tol : Float) : HReport :=
  helmholtzCheckWith Trig.invPi Trig.halfPi a v x κ L tol

end Library.Numerics.Helmholtz.Checker
