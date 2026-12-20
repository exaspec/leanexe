module

public import Library.Numerics.Poisson.Fno.Program
public import Library.Numerics.Fourier.Fno.Spec
public import Library.Numerics.Poisson.Stability

@[expose] public section

/-!
The specification of the network's Poisson checker over the reals.  The words are exact reals
through `CodeLib.IEEE64.value`.  The forcing is any function `a = z 0` of a family `z` whose one
input channel the input jets enclose on every cell (the network family's `FieldJets` with one
channel); the prediction is output channel 0 of the network family's exact continuum model `netMap`
applied to `z`.  The problem is the Poisson family's `Solves L a g₀ g₁`.  `PoissonFnoSpec` follows
the form of the polynomial checker's `CheckSpec` without its existence and uniqueness of the
solution: for every such forcing the residual word bounds `|-v'' - a|` on `[0, L]`, the boundary
word bounds both boundary errors, and the bound, at least `δ + L² ε / 8`, bounds `|v - u|` on
`[0, L]` for every solution `u`, of which no theorem of this family states existence beyond the
example's `sine_solves`.  The statement holds for every forcing that the jets enclose: which forcings those are
is a property of the input description, which `trigJets` establishes for a trigonometric series and
no theorem establishes for jets from another source.
-/

namespace Library.Numerics.Poisson.Fno

open CodeLib.IEEE64 (value Finite)
open Library.Numerics.Interval.Jets
open Library.Numerics.Fourier.Fno (ValidFno FieldJets netMap budget FnoLimits)
open Library.Numerics.Poisson.Checker (Report)

/-- Valid input: valid for the network family's `fno` with one input and one output channel, and
finite boundary values and tolerance. -/
def ValidPoissonFno (xs : Array Float) (L : Float) (vlo vhi d1lo d1hi d2lo d2hi : Array Float)
    (kinds widths modes : Array UInt64) (P : Array Float) (g₀ g₁ tol : Float) : Prop :=
  ValidFno xs L vlo vhi d1lo d1hi d2lo d2hi kinds widths modes P ∧ widths[0]!.toNat = 1 ∧
    widths[kinds.size]!.toNat = 1 ∧ Finite g₀.toBits ∧ Finite g₁.toBits ∧ Finite tol.toBits

/-- The network's prediction for the input family `z`: output channel 0 of the exact continuum
model of all layers. -/
noncomputable def prediction (P : Array Float) (kinds widths modes : Array UInt64) (L : Float)
    (z : ℕ → ℝ → ℝ) : ℝ → ℝ :=
  netMap P kinds widths modes (value L.toBits) z kinds.size 0

/-- The magnitude of the residual word within the stated limits: `2 (M + M₀) + 1` for output jets
at most `M` and input jets at most `M₀`. -/
noncomputable def residualCeiling (M M₀ : ℝ) : ℝ := 2 * (M + M₀) + 1

/-- The magnitude of the boundary word within the stated limits. -/
noncomputable def boundaryCeiling (M : ℝ) (g₀ g₁ : Float) : ℝ :=
  2 * (M + max |value g₀.toBits| |value g₁.toBits|) + 1

/-- The stated limits of acceptance: the network family's `FnoLimits` for the bounds `B` and `M₀`,
the budget after the last layer and `M₀` at most `2^590`, and boundary values at most `2^800`. -/
def PoissonFnoLimits (xs : Array Float) (L : Float) (vlo vhi d1lo d1hi d2lo d2hi : Array Float)
    (kinds widths modes : Array UInt64) (P : Array Float) (g₀ g₁ : Float) (B M₀ : ℝ) : Prop :=
  FnoLimits xs L vlo vhi d1lo d1hi d2lo d2hi kinds widths modes P B M₀ ∧
    budget kinds widths modes (value L.toBits) B M₀ kinds.size ≤ 2 ^ 590 ∧ M₀ ≤ 2 ^ 590 ∧
    |value g₀.toBits| ≤ 2 ^ 800 ∧ |value g₁.toBits| ≤ 2 ^ 800

/-- The relation of `fnoPoissonCheck`.  The status is 0, 1, 2, or 3, and 1 exactly for invalid
input.  With status 0 or 2 the three words are finite, the bound is at least `δ + L² ε / 8` for the
boundary word `δ` and the residual word `ε` and exceeds it by no more than its rounding upward, and
for every family `z` whose input channel the jets enclose, with the forcing `a = z 0` and the
prediction `v`: `v` is continuous on `[0, L]` and twice differentiable on `(0, L)`; `|-v'' - a|` is
at most `ε` at every point of `[0, L]`; `|v(0) - g₀|` and `|v(L) - g₁|` are at most `δ`; and every
solution `u` of `-u'' = a` on `(0, L)` with `u(0) = g₀` and `u(L) = g₁` lies within the bound of
`v` at every point of `[0, L]`.  Status 0 means a bound at most the tolerance as real numbers, and
status 2 a bound above it.  Valid input within `PoissonFnoLimits` gets status 0 or 2, with words
at most the ceilings. -/
def PoissonFnoSpec (xs : Array Float) (L : Float) (vlo vhi d1lo d1hi d2lo d2hi : Array Float)
    (kinds widths modes : Array UInt64) (P : Array Float) (g₀ g₁ tol : Float) (r : Report) :
    Prop :=
  (r.status = 0 ∨ r.status = 1 ∨ r.status = 2 ∨ r.status = 3) ∧
  (r.status = 1 ↔
    ¬ValidPoissonFno xs L vlo vhi d1lo d1hi d2lo d2hi kinds widths modes P g₀ g₁ tol) ∧
  ((r.status = 0 ∨ r.status = 2) →
    Finite r.bound.toBits ∧ Finite r.residual.toBits ∧ Finite r.boundary.toBits ∧
    value r.boundary.toBits + value L.toBits ^ 2 / 8 * value r.residual.toBits ≤
      value r.bound.toBits ∧
    value r.bound.toBits ≤ (1 + 1 / 2 ^ 48) *
      (value r.boundary.toBits + value L.toBits ^ 2 / 8 * value r.residual.toBits) +
        (1 + value L.toBits + value L.toBits ^ 2) / 2 ^ 1070 ∧
    ∀ z, FieldJets xs (xs.size - 1) 1 vlo vhi d1lo d1hi d2lo d2hi z →
      let v := prediction P kinds widths modes L z
      Regular (value L.toBits) v ∧
      (∀ t ∈ Set.Icc 0 (value L.toBits),
        |-deriv (deriv v) t - z 0 t| ≤ value r.residual.toBits) ∧
      |v 0 - value g₀.toBits| ≤ value r.boundary.toBits ∧
      |v (value L.toBits) - value g₁.toBits| ≤ value r.boundary.toBits ∧
      ∀ u, Solves (value L.toBits) (z 0) (value g₀.toBits) (value g₁.toBits) u →
        ∀ t ∈ Set.Icc 0 (value L.toBits), |v t - u t| ≤ value r.bound.toBits) ∧
  (r.status = 0 → value r.bound.toBits ≤ value tol.toBits) ∧
  (r.status = 2 → value tol.toBits < value r.bound.toBits) ∧
  (ValidPoissonFno xs L vlo vhi d1lo d1hi d2lo d2hi kinds widths modes P g₀ g₁ tol →
    ∀ B M₀ : ℝ, PoissonFnoLimits xs L vlo vhi d1lo d1hi d2lo d2hi kinds widths modes P g₀ g₁ B M₀ →
      (r.status = 0 ∨ r.status = 2) ∧
      value r.residual.toBits ≤
        residualCeiling (budget kinds widths modes (value L.toBits) B M₀ kinds.size) M₀ ∧
      value r.boundary.toBits ≤
        boundaryCeiling (budget kinds widths modes (value L.toBits) B M₀ kinds.size) g₀ g₁)

end Library.Numerics.Poisson.Fno
