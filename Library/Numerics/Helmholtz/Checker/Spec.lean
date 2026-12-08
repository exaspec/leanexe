module

public import Library.Numerics.Helmholtz.Checker.Program
public import Library.Numerics.Helmholtz.Polynomial
public import Library.Numerics.Polynomial.Spec
public import Library.Numerics.Interval.Cells.Spec

@[expose] public section

/-!
The specification of the Helmholtz checker over the reals.  Each coefficient array is the polynomial
`poly` of the polynomial family, with the exact values of its words; `κ` and `L` are the values of
their words.  The problem is `Solves κ L a u` of the Helmholtz family: `-u'' - κ² u = a` in
`(0, L)` with `u(0) = u(L)` and `u'(0) = u'(L)`.  `ValidH` states the input that the checker
accepts, and `CheckSpecH` the relation of its master theorem, which states the residual bound, the
two jump bounds, and the gain separately from the bound on the solution error.
-/

namespace Library.Numerics.Helmholtz.Checker

open CodeLib.IEEE64 (value Finite)
open Library.Numerics.Interval.Cells (val)
open Library.Numerics.Polynomial (poly)
open Library.Numerics.Helmholtz (Solves)
open _root_.Polynomial

/-- Valid input: finite `κ > 0` and `L > 0`, a finite tolerance, finite coefficients, and at least
two finite nondecreasing nodes, the first with value 0 and the last with the value of `L`. -/
def ValidH (a v x : Array Float) (κ L tol : Float) : Prop :=
  Finite κ.toBits ∧ 0 < value κ.toBits ∧ Finite L.toBits ∧ 0 < value L.toBits ∧
    Finite tol.toBits ∧ (∀ i < a.size, Finite a[i]!.toBits) ∧
    (∀ i < v.size, Finite v[i]!.toBits) ∧ 2 ≤ x.size ∧ (∀ j < x.size, Finite x[j]!.toBits) ∧
    (∀ i, i + 1 < x.size → val x i ≤ val x (i + 1)) ∧ val x 0 = 0 ∧
    val x (x.size - 1) = value L.toBits

/-- The relation of `helmholtzCheck`.  The status is 0, 1, 2, 3, or 4, and 1 exactly for invalid
input.  With status 0 or 2: `sin(κ L / 2) ≠ 0`; the five reported words are finite; the residual
word bounds `|-v'' - κ² v - a|` at every point of `[0, L]`; the two jump words bound
`|v(0) - v(L)|` and `|v'(0) - v'(L)|`; the gain is at least `1 / (2 |sin(κ L / 2)|)`; the bound is
at least the gain times `(L ε + δ₁) / κ + δ₀`; and the problem has a solution, unique on `[0, L]`,
from which `v` differs by at most the bound at every point of `[0, L]`.  Status 0 means a bound at
most the tolerance, and status 2 a bound above it. -/
def CheckSpecH (a v x : Array Float) (κ L tol : Float) (r : HReport) : Prop :=
  (r.status = 0 ∨ r.status = 1 ∨ r.status = 2 ∨ r.status = 3 ∨ r.status = 4) ∧
  (r.status = 1 ↔ ¬ValidH a v x κ L tol) ∧
  ((r.status = 0 ∨ r.status = 2) →
    Real.sin (value κ.toBits * value L.toBits / 2) ≠ 0 ∧
    Finite r.bound.toBits ∧ Finite r.residual.toBits ∧ Finite r.jump0.toBits ∧
    Finite r.jump1.toBits ∧ Finite r.gain.toBits ∧
    (∀ t ∈ Set.Icc 0 (value L.toBits),
      |-(derivative (derivative (poly v))).eval t - value κ.toBits ^ 2 * (poly v).eval t -
        (poly a).eval t| ≤ value r.residual.toBits) ∧
    |(poly v).eval 0 - (poly v).eval (value L.toBits)| ≤ value r.jump0.toBits ∧
    |(derivative (poly v)).eval 0 - (derivative (poly v)).eval (value L.toBits)| ≤
      value r.jump1.toBits ∧
    1 / (2 * |Real.sin (value κ.toBits * value L.toBits / 2)|) ≤ value r.gain.toBits ∧
    value r.gain.toBits * ((value L.toBits * value r.residual.toBits + value r.jump1.toBits) /
      value κ.toBits + value r.jump0.toBits) ≤ value r.bound.toBits ∧
    ∃ u, Solves (value κ.toBits) (value L.toBits) (fun t => (poly a).eval t) u ∧
      (∀ w, Solves (value κ.toBits) (value L.toBits) (fun t => (poly a).eval t) w →
        Set.EqOn w u (Set.Icc 0 (value L.toBits))) ∧
      ∀ t ∈ Set.Icc 0 (value L.toBits), |(poly v).eval t - u t| ≤ value r.bound.toBits) ∧
  (r.status = 0 → value r.bound.toBits ≤ value tol.toBits) ∧
  (r.status = 2 → value tol.toBits < value r.bound.toBits)

end Library.Numerics.Helmholtz.Checker
