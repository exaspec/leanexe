module

public import Library.Numerics.Poisson.Network.Program
public import Library.Numerics.Poisson.Checker.Spec
public import Library.Numerics.Poisson.Rectangle.Checker.Spec

@[expose] public section

/-!
The specification of the network checker over the reals.  The words of the input are exact reals
through `CodeLib.IEEE64.value`.  The candidate is the real function `net c w b d`,
`t ↦ d + Σ_{j < n} cⱼ tanh(wⱼ t + bⱼ)` with `n` the length of `c` and each parameter the exact
value of its word, at every real point.  The problem is `Solves L A g₀ g₁` of the Poisson family
with the polynomial forcing `A = (poly a).eval`.  `ValidNet` states the input that the checker
accepts, `ModerateNet` magnitudes under which it computes a bound, `residualCeilingNet` and
`boundaryCeilingNet` the magnitudes of its words there, and `CheckSpecNet` the relation of its
master theorem, in the form of the polynomial checker's `CheckSpec`, with the residual stated
through Mathlib's `deriv` of the network.
-/

namespace Library.Numerics.Poisson.Network

open CodeLib.IEEE64 (value Finite)
open Library.Numerics.Polynomial (poly)
open Library.Numerics.Poisson.Checker (cf Report candidateMagnitude)
open Library.Numerics.Poisson.Rectangle.Checker (Mesh)

/-- The network `t ↦ d + Σ_{j < n} cⱼ tanh(wⱼ t + bⱼ)` of the exact values of the parameters, with
`n` the length of `c` and a parameter past the end of its array taken as 0. -/
noncomputable def net (c w b : Array Float) (d : Float) (t : ℝ) : ℝ :=
  value d.toBits + ∑ j ∈ Finset.range c.size, cf c j * Real.tanh (cf w j * t + cf b j)

/-- Valid input: finite `L > 0`, finite boundary values, tolerance, and `d`, finite coefficients of
the forcing and finite parameters, arrays `w` and `b` of the length of `c`, and a `Mesh` of
`[0, L]`. -/
def ValidNet (a c w b x : Array Float) (d L g₀ g₁ tol : Float) : Prop :=
  Finite L.toBits ∧ 0 < value L.toBits ∧ Finite g₀.toBits ∧ Finite g₁.toBits ∧
    Finite tol.toBits ∧ Finite d.toBits ∧ (∀ i < a.size, Finite a[i]!.toBits) ∧
    (∀ i < c.size, Finite c[i]!.toBits) ∧ (∀ i < w.size, Finite w[i]!.toBits) ∧
    (∀ i < b.size, Finite b[i]!.toBits) ∧ w.size = c.size ∧ b.size = c.size ∧ Mesh x L

/-- A bound on the magnitude of the value interval of a neuron's jet with coefficient `c`. -/
noncomputable def nVal (c : ℝ) : ℝ := |c| * (1 + 1 / 2 ^ 50) + 1 / 2 ^ 1070

/-- A bound on the magnitude of the second-derivative interval of the jet of `c tanh(w t + b)`:
about `2 |c| w²`, since `tanh''` has magnitude below 1 and the jet's rule
`(1 - y²)(z'' - 2 y z'²)` evaluates `1 - y²` in `[0, 1]` and `y` in `[-1, 1]` independently. -/
noncomputable def nD2 (c w : ℝ) : ℝ :=
  |c| * (2 * (|w| + 1 / 2 ^ 1000) ^ 2 + 1 / 2 ^ 1000) * (1 + 1 / 2 ^ 40) + 1 / 2 ^ 1000

/-- A bound on the magnitude of the value interval of the network's jet on any cell:
`(1 + 2^-51)^n (|d| + Σⱼ (nVal cⱼ + 2^-1074))`, the factor bounding `n` outward-rounded sums. -/
noncomputable def netValMag (c : Array Float) (d : Float) : ℝ :=
  (1 + 1 / 2 ^ 51) ^ c.size *
    (|value d.toBits| + ∑ j ∈ Finset.range c.size, (nVal (cf c j) + 1 / 2 ^ 1074))

/-- A bound on the magnitude of the second-derivative interval of the network's jet on any cell. -/
noncomputable def netD2Mag (c w : Array Float) : ℝ :=
  (1 + 1 / 2 ^ 51) ^ c.size * ∑ j ∈ Finset.range c.size, (nD2 (cf c j) (cf w j) + 1 / 2 ^ 1074)

/-- The magnitude of the residual word under `ModerateNet`: the bound of `-V'' - A` from
`netD2Mag` and the polynomial checker's `candidateMagnitude` of the forcing at `max(1, L)`. -/
noncomputable def residualCeilingNet (a c w : Array Float) (L : Float) : ℝ :=
  (1 + 1 / 2 ^ 51) * (netD2Mag c w + candidateMagnitude a (max 1 (value L.toBits))) +
    1 / 2 ^ 1074

/-- The magnitude of the boundary word under `ModerateNet`: the bound of `V - g` at either end. -/
noncomputable def boundaryCeilingNet (c : Array Float) (d g₀ g₁ : Float) : ℝ :=
  (1 + 1 / 2 ^ 51) * (netValMag c d + max |value g₀.toBits| |value g₁.toBits|) + 1 / 2 ^ 1074

/-- Magnitudes under which the checker computes a bound: `L ≤ 2^100`, at most `2^40` neurons,
`|cⱼ|`, `|bⱼ|`, and `|d|` at most `2^150` and `|wⱼ|` at most `2^90`, the forcing's
`candidateMagnitude` at `max(1, L)` at most `2^590`, and boundary values at most `2^800` in
magnitude.  The mesh and the tolerance do not enter. -/
def ModerateNet (a c w b : Array Float) (d L g₀ g₁ : Float) : Prop :=
  value L.toBits ≤ 2 ^ 100 ∧ c.size ≤ 2 ^ 40 ∧ |value d.toBits| ≤ 2 ^ 150 ∧
    (∀ j < c.size, |cf c j| ≤ 2 ^ 150 ∧ |cf w j| ≤ 2 ^ 90 ∧ |cf b j| ≤ 2 ^ 150) ∧
    candidateMagnitude a (max 1 (value L.toBits)) ≤ 2 ^ 590 ∧ |value g₀.toBits| ≤ 2 ^ 800 ∧
    |value g₁.toBits| ≤ 2 ^ 800

/-- The relation of `poissonNetCheck`.  The status is 0, 1, 2, or 3, and 1 exactly for invalid
input.  With status 0 or 2 the three reported words are finite; the residual word bounds
`|-v''(t) - a(t)|` at every `t` of `[0, L]` for the network `v = net c w b d`; the boundary word
bounds `|v(0) - g₀|` and `|v(L) - g₁|`; the bound is at least `δ + L² ε / 8` for those two words and
exceeds it by no more than its rounding upward, a relative `2^-48` and an absolute
`(1 + L + L²) 2^-1070`; and the problem has a solution, unique on `[0, L]`, from which `v` differs
by at most the bound at every `t` of `[0, L]`.  Status 0 means a bound at most the tolerance, and
status 2 a bound above it.  Valid input with `ModerateNet` gets status 0 or 2, so status 3 arises
only outside those magnitudes; for such input the residual word is at most `residualCeilingNet`
and the boundary word at most `boundaryCeilingNet`, a priori magnitudes of the parameters, the
forcing, `L`, and the boundary values. -/
def CheckSpecNet (a c w b x : Array Float) (d L g₀ g₁ tol : Float) (r : Report) : Prop :=
  (r.status = 0 ∨ r.status = 1 ∨ r.status = 2 ∨ r.status = 3) ∧
  (r.status = 1 ↔ ¬ValidNet a c w b x d L g₀ g₁ tol) ∧
  ((r.status = 0 ∨ r.status = 2) →
    Finite r.bound.toBits ∧ Finite r.residual.toBits ∧ Finite r.boundary.toBits ∧
    (∀ t ∈ Set.Icc 0 (value L.toBits),
      |-deriv (deriv (net c w b d)) t - (poly a).eval t| ≤ value r.residual.toBits) ∧
    |net c w b d 0 - value g₀.toBits| ≤ value r.boundary.toBits ∧
    |net c w b d (value L.toBits) - value g₁.toBits| ≤ value r.boundary.toBits ∧
    value r.boundary.toBits + value L.toBits ^ 2 / 8 * value r.residual.toBits ≤
      value r.bound.toBits ∧
    value r.bound.toBits ≤ (1 + 1 / 2 ^ 48) *
      (value r.boundary.toBits + value L.toBits ^ 2 / 8 * value r.residual.toBits) +
        (1 + value L.toBits + value L.toBits ^ 2) / 2 ^ 1070 ∧
    ∃ u, Solves (value L.toBits) (poly a).eval (value g₀.toBits) (value g₁.toBits) u ∧
      (∀ u', Solves (value L.toBits) (poly a).eval (value g₀.toBits) (value g₁.toBits) u' →
        Set.EqOn u' u (Set.Icc 0 (value L.toBits))) ∧
      ∀ t ∈ Set.Icc 0 (value L.toBits), |net c w b d t - u t| ≤ value r.bound.toBits) ∧
  (r.status = 0 → value r.bound.toBits ≤ value tol.toBits) ∧
  (r.status = 2 → value tol.toBits < value r.bound.toBits) ∧
  (ValidNet a c w b x d L g₀ g₁ tol → ModerateNet a c w b d L g₀ g₁ →
    r.status = 0 ∨ r.status = 2) ∧
  (ValidNet a c w b x d L g₀ g₁ tol → ModerateNet a c w b d L g₀ g₁ →
    value r.residual.toBits ≤ residualCeilingNet a c w L ∧
      value r.boundary.toBits ≤ boundaryCeilingNet c d g₀ g₁)

end Library.Numerics.Poisson.Network
