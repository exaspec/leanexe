module

public import Library.Numerics.Poisson.Rectangle.Checker.Proof
public import Library.Numerics.Poisson.Rectangle.Example
public import Library.Numerics.Poisson.Checker.Example
import all Init.Data.Nat.Fold

@[expose] public section

/-!
The two-dimensional checker on the unit-square example.  The forcing is
`2 [x (1 - x) + y (1 - y)]`, the boundary data are 0, and the candidate is `(1 + q) u` with
`u = x (1 - x) y (1 - y)` and `q = 1/8`, all with `n = 3`.  The kernel evaluates `poissonCheck2`
on the meshes `[0, 1/2, 1]` of both sides and finds status 0 at the tolerance `0.0313`
(`example2_accepted`).  `poissonCheck2_sound` then bounds the candidate's distance from every
solution of the problem at every point of the closed square by the reported bound, which lies at
or below the tolerance; `example2_solves` of the rectangle family makes `u` such a solution, so
the bound holds for it (`example2_certified`).  The candidate differs from `u` by at most
`|q| / 16 = 0.0078125`.  The example meets `ModerateInput2` (`example2_moderate`), so the
acceptance clause of `CheckSpec2` applies to it.
-/

namespace Library.Numerics.Poisson.Rectangle.Checker

open Set
open CodeLib.IEEE64 (value Finite)
open Library.Numerics.Poisson.Rectangle (Solves2)

set_option exponentiation.threshold 4096

/-- The coefficients of the forcing `2 [x (1 - x) + y (1 - y)]`, the coefficient of `xⁱ yʲ` at
index `3 i + j`. -/
def forcing : Array Float := #[0.0, 2.0, -2.0, 2.0, 0.0, 0.0, -2.0, 0.0, 0.0]

/-- The coefficients of the candidate `(9/8) x (1 - x) y (1 - y)`. -/
def candidate : Array Float := #[0.0, 0.0, 0.0, 0.0, 1.125, -1.125, 0.0, -1.125, 1.125]

/-- The coefficients of the boundary data 0. -/
def zeros : Array Float := #[0.0, 0.0, 0.0, 0.0, 0.0, 0.0, 0.0, 0.0, 0.0]

/-- The mesh `[0, 1/2, 1]`. -/
def halves : Array Float := #[0.0, 0.5, 1.0]

/-- The checker accepts the example on two cells per side at the tolerance `0.0313`. -/
theorem example2_accepted :
    (poissonCheck2 forcing candidate zeros halves halves 3 1.0 1.0 0.0313).status = 0 := by
  decide +kernel

theorem forcing_eq : poly2 forcing 3 = fun x y => 2 * (x * (1 - x) + y * (1 - y)) := by
  obtain ⟨-, h0⟩ := Library.Numerics.Interval.zero_lit_value
  obtain ⟨f2, h2⟩ := Library.Numerics.Poisson.Checker.two_value
  have n2 : value (-2.0 : Float).toBits = -2 := by
    rw [(Library.Numerics.Interval.neg_value f2).2, h2]
  funext x y
  unfold poly2 cf2 forcing
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  norm_num [h0, h2, n2]
  ring

theorem candidate_eq :
    poly2 candidate 3 = fun x y => 9 / 8 * (x * (1 - x) * (y * (1 - y))) := by
  obtain ⟨-, h0⟩ := Library.Numerics.Interval.zero_lit_value
  obtain ⟨f98, v98⟩ := Library.Numerics.Poisson.Checker.value_9_8
  have vn : value (-1.125 : Float).toBits = -(9 / 8) := by
    rw [(Library.Numerics.Interval.neg_value f98).2, v98]
  funext x y
  unfold poly2 cf2 candidate
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  norm_num [h0, v98, vn]
  ring

theorem zeros_eq : poly2 zeros 3 = fun _ _ => 0 := by
  obtain ⟨-, h0⟩ := Library.Numerics.Interval.zero_lit_value
  funext x y
  unfold poly2 cf2 zeros
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  norm_num [h0]

/-- The example meets `ModerateInput2`: `min(Lx, Ly) = 1`, `residualMagnitude2` is about 34, and
`boundaryMagnitude2` about 9. -/
theorem example2_moderate : ModerateInput2 forcing candidate zeros 3 1.0 1.0 := by
  obtain ⟨-, h1⟩ := Library.Numerics.Interval.one_value
  obtain ⟨-, h0⟩ := Library.Numerics.Interval.zero_lit_value
  obtain ⟨f2, h2⟩ := Library.Numerics.Poisson.Checker.two_value
  have n2 : value (-2.0 : Float).toBits = -2 := by
    rw [(Library.Numerics.Interval.neg_value f2).2, h2]
  obtain ⟨f98, v98⟩ := Library.Numerics.Poisson.Checker.value_9_8
  have vn : value (-1.125 : Float).toBits = -(9 / 8) := by
    rw [(Library.Numerics.Interval.neg_value f98).2, v98]
  have e3 : (3 : UInt64).toNat = 3 := rfl
  have hw : max 1 (value (1.0 : Float).toBits) = 1 := by rw [h1]; norm_num
  refine ⟨by rw [h1]; norm_num, ?_, ?_⟩
  · rw [e3, hw]
    unfold residualMagnitude2 boxBound rcBound cf2 forcing candidate
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num [h0, h2, n2, v98, vn]
  · rw [e3, hw]
    unfold boundaryMagnitude2 boxBound dcBound cf2 candidate zeros
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num [h0, v98, vn]

/-- For every solution `u` of `-Δu = 2 [x (1 - x) + y (1 - y)]` in the open unit square with zero
boundary values, the candidate `(9/8) x (1 - x) y (1 - y)` lies within the bound that the checker
reports at every point of the closed square; `x (1 - x) y (1 - y)` is such a solution, and the
candidate lies within the bound of it; and that bound is at most the tolerance `0.0313`. -/
theorem example2_certified :
    (∀ u, Solves2 1 1 (fun x y => 2 * (x * (1 - x) + y * (1 - y))) (fun _ _ => 0) u →
      ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
        |9 / 8 * (s * (1 - s) * (t * (1 - t))) - u s t| ≤
          value (poissonCheck2 forcing candidate zeros halves halves 3 1.0 1.0
            0.0313).bound.toBits) ∧
    Solves2 1 1 (fun x y => 2 * (x * (1 - x) + y * (1 - y))) (fun _ _ => 0)
      (fun x y => x * (1 - x) * (y * (1 - y))) ∧
    (∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
      |9 / 8 * (s * (1 - s) * (t * (1 - t))) - s * (1 - s) * (t * (1 - t))| ≤
        value (poissonCheck2 forcing candidate zeros halves halves 3 1.0 1.0
          0.0313).bound.toBits) ∧
    value (poissonCheck2 forcing candidate zeros halves halves 3 1.0 1.0 0.0313).bound.toBits ≤
      value (0.0313 : Float).toBits := by
  obtain ⟨-, h1⟩ := Library.Numerics.Interval.one_value
  have hs := poissonCheck2_sound (a := forcing) (v := candidate) (g := zeros) (x := halves)
    (y := halves) (n := 3) (Lx := 1.0) (Ly := 1.0) (tol := 0.0313) (by decide) (by decide)
    (by decide) (by decide) (by decide)
  obtain ⟨-, -, hb, htol, -⟩ := hs
  obtain ⟨-, -, -, -, -, -, -, hsol⟩ := hb (Or.inl example2_accepted)
  have e3 : (3 : UInt64).toNat = 3 := rfl
  simp only [h1, e3, forcing_eq, zeros_eq, candidate_eq] at hsol
  have hu := Library.Numerics.Poisson.Rectangle.example2_solves
  exact ⟨hsol, hu, fun s hs t ht => hsol _ hu s hs t ht, htol example2_accepted⟩

end Library.Numerics.Poisson.Rectangle.Checker
