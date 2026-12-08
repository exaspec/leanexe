module

public import Library.Numerics.Poisson.Rectangle.Checker.Program
public import Library.Numerics.Poisson.Rectangle.Stability
public import Library.Numerics.Interval.Cells.Spec

@[expose] public section

/-!
The specification of the two-dimensional checker over the reals.  An array `c` of `n²` coefficient
words is the bivariate polynomial `poly2 c n x y = Σ_{i<n} Σ_{j<n} c_{ij} xⁱ yʲ`, with `c_{ij}` the
value of the word at index `i n + j`.  The problem is `Solves2 Lx Ly A G` of the rectangle family
with `A = poly2 a n` and `G = poly2 g n`, and the candidate is `poly2 v n` at every real point.
`Valid2` states the input that the checker accepts, `ModerateInput2` the magnitudes under which it
computes a bound, and `CheckSpec2` the relation of its master theorem.
-/

namespace Library.Numerics.Poisson.Rectangle.Checker

open CodeLib.IEEE64 (value Finite)
open Library.Numerics.Interval.Cells (val)
open Library.Numerics.Poisson.Checker (Report)
open Library.Numerics.Poisson.Rectangle (Solves2 laplacian OnBoundary)

/-- The value of coefficient `(i, j)` of an array of `n²` words, 0 outside `i < n` and `j < n`. -/
noncomputable def cf2 (c : Array Float) (n i j : ℕ) : ℝ :=
  if i < n ∧ j < n then value c[i * n + j]!.toBits else 0

/-- The bivariate polynomial `Σ_{i<n} Σ_{j<n} c_{ij} xⁱ yʲ` of an array of `n²` words. -/
noncomputable def poly2 (c : Array Float) (n : ℕ) (x y : ℝ) : ℝ :=
  ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, cf2 c n i j * x ^ i * y ^ j

/-- A mesh of `[0, L]`: at least two finite nondecreasing nodes, the first with value 0 and the
last with the value of `L`. -/
def Mesh (x : Array Float) (L : Float) : Prop :=
  2 ≤ x.size ∧ (∀ j < x.size, Finite x[j]!.toBits) ∧
    (∀ i, i + 1 < x.size → val x i ≤ val x (i + 1)) ∧ val x 0 = 0 ∧
    val x (x.size - 1) = value L.toBits

/-- Valid input: finite `Lx > 0` and `Ly > 0`, a finite tolerance, `n ≤ 2^16`, three arrays of
`n²` finite words, and meshes of `[0, Lx]` and `[0, Ly]`. -/
def Valid2 (a v g x y : Array Float) (n : UInt64) (Lx Ly tol : Float) : Prop :=
  Finite Lx.toBits ∧ 0 < value Lx.toBits ∧ Finite Ly.toBits ∧ 0 < value Ly.toBits ∧
    Finite tol.toBits ∧ n.toNat ≤ 2 ^ 16 ∧ a.size = n.toNat * n.toNat ∧
    v.size = n.toNat * n.toNat ∧ g.size = n.toNat * n.toNat ∧
    (∀ i < a.size, Finite a[i]!.toBits) ∧ (∀ i < v.size, Finite v[i]!.toBits) ∧
    (∀ i < g.size, Finite g[i]!.toBits) ∧ Mesh x Lx ∧ Mesh y Ly

/-- A bound on the interval that the checker computes for the residual's coefficient of `xⁱ yʲ`,
`-((i + 2)(i + 1) v_{i+2,j} + (j + 2)(j + 1) v_{i,j+2} + a_{ij})`: twice the magnitudes, plus a
term for the roundings, which grows with the two coefficients of `v`. -/
noncomputable def rcBound (a v : Array Float) (n i j : ℕ) : ℝ :=
  2 * (((i : ℝ) + 2) * ((i : ℝ) + 1) * |cf2 v n (i + 2) j| +
      ((j : ℝ) + 2) * ((j : ℝ) + 1) * |cf2 v n i (j + 2)| + |cf2 a n i j|) +
    (|cf2 v n (i + 2) j| + |cf2 v n i (j + 2)| + 1) / 2 ^ 1070

/-- A bound on the interval that the checker computes for the coefficient of `xⁱ yʲ` of `v - g`. -/
noncomputable def dcBound (v g : Array Float) (n i j : ℕ) : ℝ :=
  2 * (|cf2 v n i j| + |cf2 g n i j|) + 1 / 2 ^ 1070

/-- `(1 + 2^-51)^(4m) Σ_{i<m} Σ_{j<m} (Bᵢⱼ + 2^-1071) wxⁱ wyʲ`.  At `wx = max(1, Wx)` and
`wy = max(1, Wy)` it bounds the interval that Horner's rule in two variables computes, in either
order, with coefficient intervals bounded by `Bᵢⱼ` on a box within `[-Wx, Wx] × [-Wy, Wy]`;
`(1 + 2^-51)^(4m)` bounds the growth of `m` outward steps in each variable, and `2^-1071` the
absolute part of the roundings. -/
noncomputable def boxBound (B : ℕ → ℕ → ℝ) (m : ℕ) (wx wy : ℝ) : ℝ :=
  (1 + 1 / 2 ^ 51) ^ (4 * m) *
    ∑ i ∈ Finset.range m, ∑ j ∈ Finset.range m, (B i j + 1 / 2 ^ 1071) * wx ^ i * wy ^ j

/-- The magnitude of the residual's intervals on any box within `[-Wx, Wx] × [-Wy, Wy]`, at
`wx = max(1, Wx)` and `wy = max(1, Wy)`. -/
noncomputable def residualMagnitude2 (a v : Array Float) (n : ℕ) (wx wy : ℝ) : ℝ :=
  boxBound (rcBound a v n) n wx wy

/-- The magnitude of the intervals of `v - g` on any box within `[-Wx, Wx] × [-Wy, Wy]`, at
`wx = max(1, Wx)` and `wy = max(1, Wy)`. -/
noncomputable def boundaryMagnitude2 (v g : Array Float) (n : ℕ) (wx wy : ℝ) : ℝ :=
  boxBound (dcBound v g n) n wx wy

/-- Magnitudes under which the checker computes a bound: `min(Lx, Ly) ≤ 2^100`, and at
`wx = max(1, Lx)` and `wy = max(1, Ly)`, `residualMagnitude2` at most `2^600` and
`boundaryMagnitude2` at most `2^850`.  The meshes and the tolerance do not enter. -/
def ModerateInput2 (a v g : Array Float) (n : UInt64) (Lx Ly : Float) : Prop :=
  min (value Lx.toBits) (value Ly.toBits) ≤ 2 ^ 100 ∧
    residualMagnitude2 a v n.toNat (max 1 (value Lx.toBits)) (max 1 (value Ly.toBits)) ≤ 2 ^ 600 ∧
    boundaryMagnitude2 v g n.toNat (max 1 (value Lx.toBits)) (max 1 (value Ly.toBits)) ≤ 2 ^ 850

/-- The relation of `poissonCheck2`.  The status is 0, 1, 2, or 3, and 1 exactly for invalid
input.  With status 0 or 2 the three reported words are finite; the residual word bounds
`|-Δv - a|` at every point of the closed rectangle; the boundary word bounds `|v - g|` at every
boundary point, the corners included; with `m = min(Lx, Ly)`, the bound is at least
`δ + m² ε / 8` and exceeds it by no more than its rounding upward; and every solution of the
problem lies within the bound of `v` at every point of the closed rectangle.  Status 0 means a
bound at most the tolerance, and status 2 a bound above it.  Valid input with `ModerateInput2` gets
status 0 or 2, so status 3 arises only outside those magnitudes; for such input the residual word is
at most `residualMagnitude2` and the boundary word at most `boundaryMagnitude2`, both at
`max(1, Lx)` and `max(1, Ly)`. -/
def CheckSpec2 (a v g x y : Array Float) (n : UInt64) (Lx Ly tol : Float) (r : Report) : Prop :=
  (r.status = 0 ∨ r.status = 1 ∨ r.status = 2 ∨ r.status = 3) ∧
  (r.status = 1 ↔ ¬Valid2 a v g x y n Lx Ly tol) ∧
  ((r.status = 0 ∨ r.status = 2) →
    Finite r.bound.toBits ∧ Finite r.residual.toBits ∧ Finite r.boundary.toBits ∧
    (∀ s ∈ Set.Icc 0 (value Lx.toBits), ∀ t ∈ Set.Icc 0 (value Ly.toBits),
      |-laplacian (poly2 v n.toNat) s t - poly2 a n.toNat s t| ≤ value r.residual.toBits) ∧
    (∀ s ∈ Set.Icc 0 (value Lx.toBits), ∀ t ∈ Set.Icc 0 (value Ly.toBits),
      OnBoundary (value Lx.toBits) (value Ly.toBits) s t →
        |poly2 v n.toNat s t - poly2 g n.toNat s t| ≤ value r.boundary.toBits) ∧
    value r.boundary.toBits +
        min (value Lx.toBits) (value Ly.toBits) ^ 2 / 8 * value r.residual.toBits ≤
      value r.bound.toBits ∧
    value r.bound.toBits ≤ (1 + 1 / 2 ^ 48) * (value r.boundary.toBits +
        min (value Lx.toBits) (value Ly.toBits) ^ 2 / 8 * value r.residual.toBits) +
      (1 + min (value Lx.toBits) (value Ly.toBits) +
        min (value Lx.toBits) (value Ly.toBits) ^ 2) / 2 ^ 1070 ∧
    ∀ u, Solves2 (value Lx.toBits) (value Ly.toBits) (poly2 a n.toNat) (poly2 g n.toNat) u →
      ∀ s ∈ Set.Icc 0 (value Lx.toBits), ∀ t ∈ Set.Icc 0 (value Ly.toBits),
        |poly2 v n.toNat s t - u s t| ≤ value r.bound.toBits) ∧
  (r.status = 0 → value r.bound.toBits ≤ value tol.toBits) ∧
  (r.status = 2 → value tol.toBits < value r.bound.toBits) ∧
  (Valid2 a v g x y n Lx Ly tol → ModerateInput2 a v g n Lx Ly → r.status = 0 ∨ r.status = 2) ∧
  (Valid2 a v g x y n Lx Ly tol → ModerateInput2 a v g n Lx Ly →
    value r.residual.toBits ≤
        residualMagnitude2 a v n.toNat (max 1 (value Lx.toBits)) (max 1 (value Ly.toBits)) ∧
      value r.boundary.toBits ≤
        boundaryMagnitude2 v g n.toNat (max 1 (value Lx.toBits)) (max 1 (value Ly.toBits)))

end Library.Numerics.Poisson.Rectangle.Checker
