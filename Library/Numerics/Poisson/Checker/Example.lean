module

public import Library.Numerics.Poisson.Checker.Proof
public import Library.Numerics.Poisson.Example
import all Init.Data.Nat.Fold

@[expose] public section

/-!
The checker on the example `-u'' = 2`.  The kernel evaluates `poissonCheck` on the forcing 2,
the candidate `1.125 t - 1.125 t²`, which is `x (1 - x) + q x (1 - x)` with `q = 1/8`, the mesh
`[0, 1]` of one cell, zero boundary values, and the tolerance `0.0313`, and finds status 0
(`example_accepted`).  `poissonCheck_sound` and the uniqueness of the solution then give the
report's bound against every solution of the problem, among them `x (1 - x)`, at every point of
`[0, 1]`, and that bound lies at or below the tolerance (`example_certified`); the exact maximum
of the error is `|q| / 4 = 0.03125`.
-/

namespace Library.Numerics.Poisson.Checker

open CodeLib.IEEE64 (value Finite)
open Library.Numerics.Polynomial (poly)

set_option exponentiation.threshold 4096

/-- The checker accepts the candidate `x (1 - x) + q x (1 - x)` with `q = 1/8` for the forcing 2 on
one cell at the tolerance `0.0313`. -/
theorem example_accepted :
    (poissonCheck #[2.0] #[0.0, 1.125, -1.125] #[0.0, 1.0] 1.0 0.0 0.0 0.0313).status = 0 := by
  decide +kernel

theorem example_values :
    value (1.0 : Float).toBits = 1 ∧ value (0.0 : Float).toBits = 0 ∧
      value (2.0 : Float).toBits = 2 :=
  ⟨Library.Numerics.Interval.one_value.2, Library.Numerics.Interval.zero_lit_value.2,
    two_value.2⟩

/-- For every solution `u` of `-u'' = 2` on `(0, 1)` with zero boundary values, the candidate
`1.125 t - 1.125 t²` lies within the bound that the checker reports at every `t` of `[0, 1]`, and
that bound is at most the tolerance `0.0313`; `t (1 - t)` is such a solution
(`Library.Numerics.Poisson.example_solves`). -/
theorem example_certified :
    (∀ u, Library.Numerics.Poisson.Solves 1 (fun _ => 2) 0 0 u → ∀ t ∈ Set.Icc (0 : ℝ) 1,
      |(poly #[0.0, 1.125, -1.125]).eval t - u t| ≤
        value (poissonCheck #[2.0] #[0.0, 1.125, -1.125] #[0.0, 1.0] 1.0 0.0 0.0
          0.0313).bound.toBits) ∧
    value (poissonCheck #[2.0] #[0.0, 1.125, -1.125] #[0.0, 1.0] 1.0 0.0 0.0 0.0313).bound.toBits ≤
      value (0.0313 : Float).toBits := by
  obtain ⟨h1, h0, h2⟩ := example_values
  have hs := poissonCheck_sound (a := #[2.0]) (v := #[0.0, 1.125, -1.125]) (x := #[0.0, 1.0])
    (L := 1.0) (g₀ := 0.0) (g₁ := 0.0) (tol := 0.0313) (by decide) (by decide) (by decide)
  obtain ⟨-, -, hb, htol, -⟩ := hs
  obtain ⟨-, -, -, -, -, -, -, -, u, hu, huniq, hbd⟩ := hb (Or.inl example_accepted)
  have hpa : (poly #[2.0]).eval = fun _ => (2 : ℝ) := by
    funext t
    simp [poly, h2]
  simp only [h1, h0, hpa] at hu huniq hbd
  refine ⟨fun w hw t ht => ?_, htol example_accepted⟩
  have e : w t = u t := huniq w hw ht
  rw [e]
  exact hbd t ht

theorem value_9_8 : Finite (1.125 : Float).toBits ∧ value (1.125 : Float).toBits = 9 / 8 := by
  have hb : (1.125 : Float).toBits = 0x3FF2000000000000 := by decide +kernel
  have hs : Wasm.IEEE64.scaledValue 0x3FF2000000000000 = 9 * 2 ^ 1071 := by decide +kernel
  refine ⟨?_, ?_⟩
  · rw [hb]; unfold CodeLib.IEEE64.Finite; decide +kernel
  · simp only [hb, value, hs]; push_cast; norm_num

/-- The example with `q = 1/8` meets `ModerateInput`: `L = 1`, `residualMagnitude` about 17, and
`candidateMagnitude` about 2.25. -/
theorem example_moderate : ModerateInput #[2.0] #[0.0, 1.125, -1.125] 1.0 0.0 0.0 := by
  obtain ⟨h1, h0, h2⟩ := example_values
  obtain ⟨f98, v98⟩ := value_9_8
  have vn : value (-1.125 : Float).toBits = -(9 / 8) := by
    rw [(Library.Numerics.Interval.neg_value f98).2, v98]
  have e2 : (#[0.0, 1.125, -1.125] : Array Float)[2]! = -1.125 := rfl
  have e1 : (#[0.0, 1.125, -1.125] : Array Float)[1]! = 1.125 := rfl
  have e0 : (#[0.0, 1.125, -1.125] : Array Float)[0]! = 0.0 := rfl
  have a0 : (#[2.0] : Array Float)[0]! = 2.0 := rfl
  have hw : max 1 (value (1.0 : Float).toBits) = 1 := by rw [h1]; norm_num
  refine ⟨by rw [h1]; norm_num, ?_, ?_, by rw [h0]; norm_num, by rw [h0]; norm_num⟩
  · rw [hw]
    unfold residualMagnitude rsize coeffBound cf
    simp only [List.size_toArray, List.length_cons, List.length_nil]
    norm_num [Finset.sum_range_succ, e2, a0, vn, h2]
  · rw [hw]
    unfold candidateMagnitude Library.Numerics.Polynomial.raisedSum
      Library.Numerics.Polynomial.degree
    simp only [List.size_toArray, List.length_cons, List.length_nil]
    norm_num [Finset.sum_range_succ, e0, e1, e2, h0, v98, vn]

end Library.Numerics.Poisson.Checker
