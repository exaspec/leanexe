module

public import Library.Numerics.Poisson.Checker.Program
public import Library.Numerics.Poisson.Polynomial
public import Library.Numerics.Polynomial.Spec
public import Library.Numerics.Interval.Cells.Spec

@[expose] public section

/-!
The specification of the checker over the reals.  The words of the input are exact reals through
`CodeLib.IEEE64.value`, and an array of coefficients is the polynomial `poly` of the polynomial
family, `Σᵢ value(c[i]) Xⁱ`.  The problem is `Solves L A g₀ g₁` of the Poisson family with
`A = (poly a).eval`, and the candidate is the polynomial `poly v` at every real point.  `Valid`
states the input that the checker accepts, `ModerateInput` magnitudes under which it computes a
bound, `residualCeiling` and `boundaryCeiling` the magnitudes of its words there, and `CheckSpec`
the relation of its master theorem.
-/

namespace Library.Numerics.Poisson.Checker

open CodeLib.IEEE64 (value Finite)
open Library.Numerics.Polynomial (poly raisedSum degree)
open Library.Numerics.Interval.Cells (val)

/-- Valid input: finite `L > 0`, finite boundary values and tolerance, finite coefficients, and at
least two finite nondecreasing nodes, the first with value 0 and the last with the value of `L`. -/
def Valid (a v x : Array Float) (L g₀ g₁ tol : Float) : Prop :=
  Finite L.toBits ∧ 0 < value L.toBits ∧ Finite g₀.toBits ∧ Finite g₁.toBits ∧
    Finite tol.toBits ∧ (∀ i < a.size, Finite a[i]!.toBits) ∧
    (∀ i < v.size, Finite v[i]!.toBits) ∧ 2 ≤ x.size ∧ (∀ j < x.size, Finite x[j]!.toBits) ∧
    (∀ i, i + 1 < x.size → val x i ≤ val x (i + 1)) ∧ val x 0 = 0 ∧
    val x (x.size - 1) = value L.toBits

/-- The value of coefficient `i` of an array, 0 past its end. -/
noncomputable def cf (a : Array Float) (i : ℕ) : ℝ := if i < a.size then value a[i]!.toBits else 0

/-- The number of the residual's coefficients, the larger of `a.size` and `v.size - 2`. -/
def rsize (a v : Array Float) : ℕ := max a.size (v.size - 2)

/-- A bound on the magnitude of the interval that the checker computes for the residual's
coefficient of `tᵏ`, `-((k + 2) (k + 1) v_{k+2} + a_k)`: twice the magnitudes, plus a term for the
absolute part of the outward roundings, which grows with `|v_{k+2}|`. -/
noncomputable def coeffBound (a v : Array Float) (k : ℕ) : ℝ :=
  2 * (((k : ℝ) + 2) * ((k : ℝ) + 1) * |cf v (k + 2)| + |cf a k|) +
    (|cf v (k + 2)| + 1) / 2 ^ 1070

/-- `2 (1 + 2^-51)^(2m) Σ_{k<m} (k + 1) (coeffBound k + 2^-1072) wᵏ` with `m = rsize a v`, which
bounds the intervals of the residual and of its derivative that the checker computes on any part of
`[-w, w]`; `(1 + 2^-51)^(2m)` bounds the growth of `m` outward-rounded steps. -/
noncomputable def residualMagnitude (a v : Array Float) (w : ℝ) : ℝ :=
  2 * (1 + 1 / 2 ^ 51) ^ (2 * rsize a v) *
    ∑ k ∈ Finset.range (rsize a v), ((k : ℝ) + 1) * (coeffBound a v k + 1 / 2 ^ 1072) * w ^ k

/-- `(1 + 2^-51)^(2n) Σᵢ (|vᵢ| + 2^-1072) wⁱ`, which bounds the intervals of the candidate that the
checker computes on any part of `[-w, w]`. -/
noncomputable def candidateMagnitude (v : Array Float) (w : ℝ) : ℝ :=
  (1 + 1 / 2 ^ 51) ^ (2 * degree v) * raisedSum v w

/-- Magnitudes under which the checker computes a bound: `L ≤ 2^100`, `residualMagnitude` at most
`2^440` and `candidateMagnitude` at most `2^800` at `max(1, L)`, and boundary values at most
`2^800` in magnitude.  The mesh does not enter. -/
def ModerateInput (a v : Array Float) (L g₀ g₁ : Float) : Prop :=
  value L.toBits ≤ 2 ^ 100 ∧ residualMagnitude a v (max 1 (value L.toBits)) ≤ 2 ^ 440 ∧
    candidateMagnitude v (max 1 (value L.toBits)) ≤ 2 ^ 800 ∧ |value g₀.toBits| ≤ 2 ^ 800 ∧
    |value g₁.toBits| ≤ 2 ^ 800

/-- The magnitude of the residual word under `ModerateInput`: `(D + D L)(1 + 2^-49) + (D + 1) 2^-1072`
with `D = residualMagnitude a v (max 1 L)`, which bounds the node intervals and slope bounds of every
cell, so that the ends of `regionBound` over `[0, L]` lie within it. -/
noncomputable def residualCeiling (a v : Array Float) (L : Float) : ℝ :=
  (residualMagnitude a v (max 1 (value L.toBits)) +
      residualMagnitude a v (max 1 (value L.toBits)) * value L.toBits) * (1 + 1 / 2 ^ 49) +
    (residualMagnitude a v (max 1 (value L.toBits)) + 1) / 2 ^ 1072

/-- The magnitude of the boundary word under `ModerateInput`:
`(1 + 2^-51)(C + max(|g₀|, |g₁|)) + 2^-1074` with `C = candidateMagnitude v (max 1 L)`, which bounds
the candidate's interval at 0 and at `L`, so that the sum bounds the interval of `v(t) - g` at both
ends. -/
noncomputable def boundaryCeiling (v : Array Float) (L g₀ g₁ : Float) : ℝ :=
  (1 + 1 / 2 ^ 51) * (candidateMagnitude v (max 1 (value L.toBits)) +
    max |value g₀.toBits| |value g₁.toBits|) + 1 / 2 ^ 1074

/-- The relation of `poissonCheck`.  The status is 0, 1, 2, or 3, and 1 exactly for invalid input.
With status 0 or 2 the three reported words are finite; the residual word bounds
`|-v''(t) - a(t)|` at every `t` of `[0, L]`; the boundary word bounds `|v(0) - g₀|` and
`|v(L) - g₁|`; the bound is at least `δ + L² ε / 8` for those two words and exceeds it by no more
than its rounding upward, a relative `2^-48` and an absolute `(1 + L + L²) 2^-1070`; and the problem
has a solution, unique on `[0, L]`, from which `v` differs by at most the bound at every `t` of
`[0, L]`.
Status 0 means a bound at most the tolerance, and status 2 a bound above it.  Valid input with
`ModerateInput` gets status 0 or 2, so status 3 arises only outside those magnitudes; for such input
the residual word is at most `residualCeiling` and the boundary word at most `boundaryCeiling`, a
priori magnitudes of the coefficients, `L`, and the boundary values. -/
def CheckSpec (a v x : Array Float) (L g₀ g₁ tol : Float) (r : Report) : Prop :=
  (r.status = 0 ∨ r.status = 1 ∨ r.status = 2 ∨ r.status = 3) ∧
  (r.status = 1 ↔ ¬Valid a v x L g₀ g₁ tol) ∧
  ((r.status = 0 ∨ r.status = 2) →
    Finite r.bound.toBits ∧ Finite r.residual.toBits ∧ Finite r.boundary.toBits ∧
    (∀ t ∈ Set.Icc 0 (value L.toBits),
      |-(poly v).derivative.derivative.eval t - (poly a).eval t| ≤ value r.residual.toBits) ∧
    |(poly v).eval 0 - value g₀.toBits| ≤ value r.boundary.toBits ∧
    |(poly v).eval (value L.toBits) - value g₁.toBits| ≤ value r.boundary.toBits ∧
    value r.boundary.toBits + value L.toBits ^ 2 / 8 * value r.residual.toBits ≤
      value r.bound.toBits ∧
    value r.bound.toBits ≤ (1 + 1 / 2 ^ 48) *
      (value r.boundary.toBits + value L.toBits ^ 2 / 8 * value r.residual.toBits) +
        (1 + value L.toBits + value L.toBits ^ 2) / 2 ^ 1070 ∧
    ∃ u, Solves (value L.toBits) (poly a).eval (value g₀.toBits) (value g₁.toBits) u ∧
      (∀ w, Solves (value L.toBits) (poly a).eval (value g₀.toBits) (value g₁.toBits) w →
        Set.EqOn w u (Set.Icc 0 (value L.toBits))) ∧
      ∀ t ∈ Set.Icc 0 (value L.toBits), |(poly v).eval t - u t| ≤ value r.bound.toBits) ∧
  (r.status = 0 → value r.bound.toBits ≤ value tol.toBits) ∧
  (r.status = 2 → value tol.toBits < value r.bound.toBits) ∧
  (Valid a v x L g₀ g₁ tol → ModerateInput a v L g₀ g₁ → r.status = 0 ∨ r.status = 2) ∧
  (Valid a v x L g₀ g₁ tol → ModerateInput a v L g₀ g₁ →
    value r.residual.toBits ≤ residualCeiling a v L ∧
      value r.boundary.toBits ≤ boundaryCeiling v L g₀ g₁)

end Library.Numerics.Poisson.Checker
