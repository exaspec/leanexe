module

public import Library.Numerics.Helmholtz.Checker.Proof
import all Init.Data.Nat.Fold

@[expose] public section

/-!
Two examples through the Helmholtz checker on `[0, 1]`, with the candidate `(1 + 2^-10) u` for the
solution `u = x² (1 - x)²` and the mesh of eighths.  For every `κ`, `u` has equal values and slopes
at the two ends and solves the periodic problem with the forcing
`-u'' - κ² u = -2 + 12 x - (12 + κ²) x² + 2 κ² x³ - κ² x⁴` (`bump_solves`), whose coefficients are
binary64 words for `κ = 3` and `κ = 6.25`.  The candidate's exact error is `2^-10 u ≤ 2^-14`.

Away from a resonance, `κ = 3` with `sin(3/2) = 0.997`: the kernel's evaluation gives status 0 at
the tolerance `2^-10` (`example_accepted`), and the candidate lies within the reported bound of `u`
at every point of `[0, 1]` (`example_certified`).

Near the resonance `2π`, `κ = 6.25` with `sin(3.125) = 0.0166`: the kernel's evaluation gives
status 2 at the tolerance `2^-9` (`example_resonant`), although every solution lies within `2^-14`
of the candidate, 32 times below the tolerance.  The stability bound of `helmholtz_stability`
itself is too large there: the residual is `2^-9` in magnitude at 0, and the residual's constant
`gainR (25/4) 1`, about 3.06, exceeds 1 (`gainR_resonant`), so that bound with any residual bound
valid on `[0, 1]` exceeds the tolerance, and the checker's bound exceeds it further.
-/

namespace Library.Numerics.Helmholtz.Checker

open Set
open CodeLib.IEEE64 (value Finite)
open Library.Numerics.Polynomial (poly)
open Library.Numerics.Helmholtz (Solves helmholtz_unique)
open _root_.Polynomial

set_option exponentiation.threshold 4096

/-- The coefficients of the forcing for `κ = 3`, `-2 + 12 x - 21 x² + 18 x³ - 9 x⁴`. -/
def forcing : Array Float := #[-2.0, 12.0, -21.0, 18.0, -9.0]

/-- The coefficients of the forcing for `κ = 6.25`, with `κ² = 39.0625`. -/
def forcing6 : Array Float := #[-2.0, 12.0, -51.0625, 78.125, -39.0625]

/-- The coefficients of the candidate `(1 + 2^-10) x² (1 - x)²`. -/
def candidate : Array Float := #[0.0, 0.0, 1.0009765625, -2.001953125, 1.0009765625]

/-- The mesh of eighths of `[0, 1]`. -/
def eighths : Array Float := #[0.0, 0.125, 0.25, 0.375, 0.5, 0.625, 0.75, 0.875, 1.0]

/-- Away from a resonance, the checker accepts the example at the tolerance `2^-10`. -/
theorem example_accepted :
    (helmholtzCheck forcing candidate eighths 3.0 1.0 0.0009765625).status = 0 := by
  decide +kernel

/-- Near the resonance `2π`, the checker reports status 2 at the tolerance `2^-9`. -/
theorem example_resonant_status :
    (helmholtzCheck forcing6 candidate eighths 6.25 1.0 0.001953125).status = 2 := by
  decide +kernel

theorem lit_value {f : Float} {w : UInt64} {n : ℝ} (hb : f.toBits = w)
    (hs : (Wasm.IEEE64.scaledValue w : ℝ) = n * 2 ^ 1074) : value f.toBits = n := by
  rw [hb]
  simp only [value]
  rw [hs]
  field_simp

theorem neg_lit {f : Float} {n : ℝ} (hf : Finite f.toBits) (h : value f.toBits = n) :
    value (-f).toBits = -n := by
  rw [(Library.Numerics.Interval.neg_value hf).2, h]

theorem values :
    value (2.0 : Float).toBits = 2 ∧ value (12.0 : Float).toBits = 12 ∧
      value (21.0 : Float).toBits = 21 ∧ value (18.0 : Float).toBits = 18 ∧
      value (9.0 : Float).toBits = 9 ∧ value (3.0 : Float).toBits = 3 ∧
      value (6.25 : Float).toBits = 25 / 4 ∧ value (51.0625 : Float).toBits = 817 / 16 ∧
      value (78.125 : Float).toBits = 625 / 8 ∧ value (39.0625 : Float).toBits = 625 / 16 ∧
      value (1.0009765625 : Float).toBits = 1025 / 1024 ∧
      value (2.001953125 : Float).toBits = 1025 / 512 ∧
      value (0.0009765625 : Float).toBits = 1 / 1024 ∧
      value (0.001953125 : Float).toBits = 1 / 512 := by
  refine ⟨lit_value (w := 0x4000000000000000) (by decide +kernel) ?_,
    lit_value (w := 0x4028000000000000) (by decide +kernel) ?_,
    lit_value (w := 0x4035000000000000) (by decide +kernel) ?_,
    lit_value (w := 0x4032000000000000) (by decide +kernel) ?_,
    lit_value (w := 0x4022000000000000) (by decide +kernel) ?_,
    lit_value (w := 0x4008000000000000) (by decide +kernel) ?_,
    lit_value (w := 0x4019000000000000) (by decide +kernel) ?_,
    lit_value (w := 0x4049880000000000) (by decide +kernel) ?_,
    lit_value (w := 0x4053880000000000) (by decide +kernel) ?_,
    lit_value (w := 0x4043880000000000) (by decide +kernel) ?_,
    lit_value (w := 0x3FF0040000000000) (by decide +kernel) ?_,
    lit_value (w := 0x4000040000000000) (by decide +kernel) ?_,
    lit_value (w := 0x3F50000000000000) (by decide +kernel) ?_,
    lit_value (w := 0x3F60000000000000) (by decide +kernel) ?_⟩
  · have h : Wasm.IEEE64.scaledValue 0x4000000000000000 = 2 * 2 ^ 1074 := by decide +kernel
    rw [h]; push_cast; ring
  · have h : Wasm.IEEE64.scaledValue 0x4028000000000000 = 12 * 2 ^ 1074 := by decide +kernel
    rw [h]; push_cast; ring
  · have h : Wasm.IEEE64.scaledValue 0x4035000000000000 = 21 * 2 ^ 1074 := by decide +kernel
    rw [h]; push_cast; ring
  · have h : Wasm.IEEE64.scaledValue 0x4032000000000000 = 18 * 2 ^ 1074 := by decide +kernel
    rw [h]; push_cast; ring
  · have h : Wasm.IEEE64.scaledValue 0x4022000000000000 = 9 * 2 ^ 1074 := by decide +kernel
    rw [h]; push_cast; ring
  · have h : Wasm.IEEE64.scaledValue 0x4008000000000000 = 3 * 2 ^ 1074 := by decide +kernel
    rw [h]; push_cast; ring
  · have h : Wasm.IEEE64.scaledValue 0x4019000000000000 = 25 * 2 ^ 1072 := by decide +kernel
    rw [h]; push_cast; ring
  · have h : Wasm.IEEE64.scaledValue 0x4049880000000000 = 817 * 2 ^ 1070 := by decide +kernel
    rw [h]; push_cast; ring
  · have h : Wasm.IEEE64.scaledValue 0x4053880000000000 = 625 * 2 ^ 1071 := by decide +kernel
    rw [h]; push_cast; ring
  · have h : Wasm.IEEE64.scaledValue 0x4043880000000000 = 625 * 2 ^ 1070 := by decide +kernel
    rw [h]; push_cast; ring
  · have h : Wasm.IEEE64.scaledValue 0x3FF0040000000000 = 1025 * 2 ^ 1064 := by decide +kernel
    rw [h]; push_cast; ring
  · have h : Wasm.IEEE64.scaledValue 0x4000040000000000 = 1025 * 2 ^ 1065 := by decide +kernel
    rw [h]; push_cast; ring
  · have h : Wasm.IEEE64.scaledValue 0x3F50000000000000 = 2 ^ 1064 := by decide +kernel
    rw [h]; push_cast; ring
  · have h : Wasm.IEEE64.scaledValue 0x3F60000000000000 = 2 ^ 1065 := by decide +kernel
    rw [h]; push_cast; ring

/-- The forcing for `κ = 3` as a function. -/
theorem forcing_eval (t : ℝ) :
    (poly forcing).eval t =
      -2 + 12 * t - (12 + 3 ^ 2) * t ^ 2 + 2 * 3 ^ 2 * t ^ 3 - 3 ^ 2 * t ^ 4 := by
  obtain ⟨v2, v12, v21, v18, v9, -⟩ := values
  have n2 := neg_lit (by unfold CodeLib.IEEE64.Finite; decide +kernel) v2
  have n21 := neg_lit (by unfold CodeLib.IEEE64.Finite; decide +kernel) v21
  have n9 := neg_lit (by unfold CodeLib.IEEE64.Finite; decide +kernel) v9
  unfold poly forcing
  simp only [List.size_toArray, List.length_cons, List.length_nil, Finset.sum_range_succ,
    Finset.sum_range_zero, eval_add, eval_mul, eval_C, eval_pow, eval_X]
  norm_num [n2, v12, n21, v18, n9]
  ring

/-- The forcing for `κ = 6.25` as a function. -/
theorem forcing6_eval (t : ℝ) :
    (poly forcing6).eval t = -2 + 12 * t - (12 + (25 / 4) ^ 2) * t ^ 2 +
      2 * (25 / 4) ^ 2 * t ^ 3 - (25 / 4) ^ 2 * t ^ 4 := by
  obtain ⟨v2, v12, -, -, -, -, -, v51, v78, v39, -⟩ := values
  have n2 := neg_lit (by unfold CodeLib.IEEE64.Finite; decide +kernel) v2
  have n51 := neg_lit (by unfold CodeLib.IEEE64.Finite; decide +kernel) v51
  have n39 := neg_lit (by unfold CodeLib.IEEE64.Finite; decide +kernel) v39
  unfold poly forcing6
  simp only [List.size_toArray, List.length_cons, List.length_nil, Finset.sum_range_succ,
    Finset.sum_range_zero, eval_add, eval_mul, eval_C, eval_pow, eval_X]
  norm_num [n2, v12, n51, v78, n39]
  ring

/-- The candidate as a function. -/
theorem candidate_eval (t : ℝ) :
    (poly candidate).eval t = 1025 / 1024 * (t ^ 2 * (1 - t) ^ 2) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, vs, v2s, -⟩ := values
  have n2s := neg_lit (by unfold CodeLib.IEEE64.Finite; decide +kernel) v2s
  have v0 := Library.Numerics.Interval.zero_lit_value.2
  unfold poly candidate
  simp only [List.size_toArray, List.length_cons, List.length_nil, Finset.sum_range_succ,
    Finset.sum_range_zero, eval_add, eval_mul, eval_C, eval_pow, eval_X]
  norm_num [vs, n2s, v0]
  ring

/-- `x² (1 - x)²` as a polynomial. -/
noncomputable def solPoly : ℝ[X] := X ^ 2 - 2 * X ^ 3 + X ^ 4

theorem solPoly_eval (t : ℝ) : solPoly.eval t = t ^ 2 * (1 - t) ^ 2 := by
  simp [solPoly]; ring

theorem solPoly_d1 (t : ℝ) : (derivative solPoly).eval t = 2 * t - 6 * t ^ 2 + 4 * t ^ 3 := by
  simp [solPoly]; ring

theorem solPoly_d2 (t : ℝ) :
    (derivative (derivative solPoly)).eval t = 2 - 12 * t + 12 * t ^ 2 := by
  simp [solPoly]; ring

/-- **The solution for every `κ`.**  `x² (1 - x)²` solves
`-u'' - κ² u = -2 + 12 x - (12 + κ²) x² + 2 κ² x³ - κ² x⁴` on `(0, 1)` with equal values and slopes
at the ends. -/
theorem bump_solves (κ : ℝ) :
    Solves κ 1 (fun t => -2 + 12 * t - (12 + κ ^ 2) * t ^ 2 + 2 * κ ^ 2 * t ^ 3 - κ ^ 2 * t ^ 4)
      (fun t => t ^ 2 * (1 - t) ^ 2) := by
  have e : (fun t : ℝ => t ^ 2 * (1 - t) ^ 2) = fun t => solPoly.eval t :=
    funext fun t => (solPoly_eval t).symm
  have hd : deriv (fun t => solPoly.eval t) = fun t => (derivative solPoly).eval t :=
    funext fun t => solPoly.deriv
  have hdd : deriv (fun t => (derivative solPoly).eval t) =
      fun t => (derivative (derivative solPoly)).eval t :=
    funext fun t => (derivative solPoly).deriv
  rw [e]
  refine ⟨Library.Numerics.Helmholtz.regular_polynomial solPoly 1, fun t _ => ?_, ?_, ?_⟩
  · rw [hd, hdd]
    beta_reduce
    rw [solPoly_d2, solPoly_eval]
    ring
  · simp [solPoly_eval]
  · rw [hd]
    beta_reduce
    rw [solPoly_d1, solPoly_d1]
    norm_num

theorem bump_le {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : t ^ 2 * (1 - t) ^ 2 ≤ 1 / 16 := by
  have h : t * (1 - t) ≤ 1 / 4 := by nlinarith [sq_nonneg (t - 1 / 2)]
  have h0 : 0 ≤ t * (1 - t) := mul_nonneg ht.1 (by linarith [ht.2])
  calc t ^ 2 * (1 - t) ^ 2 = (t * (1 - t)) ^ 2 := by ring
    _ ≤ (1 / 4) ^ 2 := pow_le_pow_left₀ h0 h 2
    _ = 1 / 16 := by norm_num

/-- **The certified example away from a resonance.**  With `κ = 3`, the candidate
`(1 + 2^-10) x² (1 - x)²` lies within the reported bound of the solution `x² (1 - x)²` at every
point of `[0, 1]`, and the bound is at most the tolerance `2^-10`. -/
theorem example_certified :
    (∀ t ∈ Icc (0 : ℝ) 1, |1025 / 1024 * (t ^ 2 * (1 - t) ^ 2) - t ^ 2 * (1 - t) ^ 2| ≤
      value (helmholtzCheck forcing candidate eighths 3.0 1.0 0.0009765625).bound.toBits) ∧
    value (helmholtzCheck forcing candidate eighths 3.0 1.0 0.0009765625).bound.toBits ≤
      1 / 1024 := by
  obtain ⟨-, -, -, -, -, v3, -, -, -, -, -, -, vt, -⟩ := values
  have v1 := Library.Numerics.Interval.one_value.2
  have hs := helmholtzCheck_sound (a := forcing) (v := candidate) (x := eighths) (κ := 3.0)
    (L := 1.0) (tol := 0.0009765625) (by decide) (by decide) (by decide)
  obtain ⟨-, -, hb, htol, -⟩ := hs
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, u, hu, huniq, hbd⟩ := hb (Or.inl example_accepted)
  simp only [v3, v1] at hu huniq hbd
  have hsol : Solves 3 1 (fun t => (poly forcing).eval t) (fun t => t ^ 2 * (1 - t) ^ 2) := by
    have := bump_solves 3
    simp only [← forcing_eval] at this
    exact this
  have heq := huniq _ hsol
  refine ⟨fun t ht => ?_, by rw [← vt]; exact htol example_accepted⟩
  have h := hbd t ht
  rw [candidate_eval] at h
  have e : u t = t ^ 2 * (1 - t) ^ 2 := (heq ht).symm
  rw [e] at h
  exact h

/-- The candidate as a polynomial, `(1025/1024) x² (1 - x)²`. -/
theorem candidate_poly : poly candidate = C (1025 / 1024) * solPoly := by
  apply Polynomial.funext
  intro t
  rw [candidate_eval, eval_mul, eval_C, solPoly_eval]

/-- At `κ = 6.25` the candidate's residual is `-2^-9` at 0. -/
theorem residual6_zero :
    |-(derivative (derivative (poly candidate))).eval 0 - (25 / 4) ^ 2 * (poly candidate).eval 0 -
      (poly forcing6).eval 0| = 1 / 512 := by
  rw [candidate_poly, derivative_C_mul, derivative_C_mul, eval_mul, eval_C, eval_mul, eval_C,
    solPoly_d2, solPoly_eval, forcing6_eval]
  norm_num

/-- The residual's constant at `κ = 6.25` and `L = 1` exceeds 1: its numerator
`∫₀^{25/8} |cos s| ds` is at least `∫₀^{π/2} cos s ds = 1`, and its denominator
`(25/4)² |sin(25/8)|` is at most `39.0625 (π - 25/8) < 1`. -/
theorem gainR_resonant : 1 < Library.Numerics.Helmholtz.gainR (25 / 4) 1 := by
  rw [Library.Numerics.Helmholtz.gainR_eq (by norm_num)]
  have hpi := Real.pi_lt_d4
  have hpi3 := Real.pi_gt_d2
  rw [show (25 / 4 : ℝ) * 1 / 2 = 25 / 8 by norm_num]
  have h1 : (∫ s in (0 : ℝ)..Real.pi / 2, |Real.cos s|) = 1 := by
    rw [intervalIntegral.integral_congr (g := Real.cos) fun s hs => by
      rw [uIcc_of_le (by positivity)] at hs
      exact abs_of_nonneg (Real.cos_nonneg_of_mem_Icc ⟨by linarith [hs.1], hs.2⟩)]
    rw [integral_cos]
    simp
  have hnum : 1 ≤ ∫ s in (0 : ℝ)..25 / 8, |Real.cos s| := by
    rw [← h1]
    exact intervalIntegral.integral_mono_interval le_rfl (by positivity) (by linarith)
      (Filter.Eventually.of_forall fun s => by simp only [Pi.zero_apply]; exact abs_nonneg _)
      (Real.continuous_cos.abs.intervalIntegrable _ _)
  have hs : |Real.sin (25 / 8)| ≤ Real.pi - 25 / 8 := by
    rw [← Real.sin_pi_sub, abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith)
      (by linarith))]
    exact Real.sin_le (by linarith)
  have hs0 : 0 < |Real.sin (25 / 8)| := by
    rw [← Real.sin_pi_sub]
    exact abs_pos.mpr (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)).ne'
  rw [lt_div_iff₀ (by positivity)]
  nlinarith

/-- **A sound bound too large for the tolerance.**  With `κ = 6.25`, near the resonance `2π`, the
checker reports status 2 at the tolerance `2^-9`, with a gain of at least `1 / (2 |sin(3.125)|)`;
the stability bound of `helmholtz_stability`, `gainR (25/4) 1` times any bound on the candidate's
residual over `[0, 1]`, already exceeds the tolerance; and every solution lies within `2^-14` of
the candidate at every point of `[0, 1]`, below the tolerance. -/
theorem example_resonant :
    (helmholtzCheck forcing6 candidate eighths 6.25 1.0 0.001953125).status = 2 ∧
    1 / (2 * |Real.sin (25 / 4 * 1 / 2)|) ≤
      value (helmholtzCheck forcing6 candidate eighths 6.25 1.0 0.001953125).gain.toBits ∧
    (∀ ε : ℝ, (∀ t ∈ Icc (0 : ℝ) 1, |-(derivative (derivative (poly candidate))).eval t -
        (25 / 4) ^ 2 * (poly candidate).eval t - (poly forcing6).eval t| ≤ ε) →
      value (0.001953125 : Float).toBits < Library.Numerics.Helmholtz.gainR (25 / 4) 1 * ε) ∧
    (∀ u, Solves (25 / 4) 1 (fun t => (poly forcing6).eval t) u →
      ∀ t ∈ Icc (0 : ℝ) 1, |(poly candidate).eval t - u t| ≤ 1 / 16384) ∧
    (1 : ℝ) / 16384 < value (0.001953125 : Float).toBits := by
  obtain ⟨-, -, -, -, -, -, v6, -, -, -, -, -, -, vt⟩ := values
  have v1 := Library.Numerics.Interval.one_value.2
  have hs := helmholtzCheck_sound (a := forcing6) (v := candidate) (x := eighths) (κ := 6.25)
    (L := 1.0) (tol := 0.001953125) (by decide) (by decide) (by decide)
  obtain ⟨-, -, hb, -, -⟩ := hs
  obtain ⟨hsin, -, -, -, -, -, -, -, -, hg, -⟩ := hb (Or.inr example_resonant_status)
  rw [v6, v1] at hsin hg
  have hsol : Solves (25 / 4) 1 (fun t => (poly forcing6).eval t)
      (fun t => t ^ 2 * (1 - t) ^ 2) := by
    have := bump_solves (25 / 4)
    simp only [← forcing6_eval] at this
    exact this
  refine ⟨example_resonant_status, hg, fun ε hε => ?_, fun u hu t ht => ?_,
    by rw [vt]; norm_num⟩
  · have h0 := hε 0 ⟨le_rfl, zero_le_one⟩
    rw [residual6_zero] at h0
    have hG := gainR_resonant
    rw [vt]
    nlinarith
  · have heq := helmholtz_unique (by norm_num) zero_le_one hsin hsol hu ht
    rw [heq, candidate_eval]
    beta_reduce
    have hb := bump_le ht
    have h0 : 0 ≤ t ^ 2 * (1 - t) ^ 2 := by positivity
    rw [show 1025 / 1024 * (t ^ 2 * (1 - t) ^ 2) - t ^ 2 * (1 - t) ^ 2 =
      (t ^ 2 * (1 - t) ^ 2) / 1024 by ring, abs_of_nonneg (by positivity)]
    linarith

end Library.Numerics.Helmholtz.Checker
