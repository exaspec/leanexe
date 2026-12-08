module

public import Library.Numerics.Helmholtz.Polynomial

@[expose] public section

/-!
The jump terms of the stability bound are attained.  For the problem with zero forcing, whose
solution on `[0, L]` is 0, the function `jumpFix κ L d₀ 0` is regular, has residual 0 and the
jumps `d₀` and 0, and reaches `|d₀| / (2 |sin(κ L / 2)|)` at `x = L/2 + π/(2κ)`, which lies in
`[0, L]` when `κ L / 2 ≥ π / 2` (`jump0_attained`).  `jumpFix κ L 0 d₁` has the jumps 0 and `d₁`
and reaches `|d₁| / (2 κ |sin(κ L / 2)|)` at `x = L/2` (`jump1_attained`).  Both coefficients of
`helmholtz_stability` are therefore sharp, and a bound on the error in terms of the residual and the
jumps must grow as `sin(κ L / 2)` tends to 0.
-/

namespace Library.Numerics.Helmholtz

open Set Real

/-- `jumpFix κ L d₀ d₁` is regular on every interval, with derivative `jumpFixD` and second
derivative `-κ² jumpFix`. -/
theorem jumpFix_regular {κ : ℝ} (hκ : κ ≠ 0) (L d₀ d₁ : ℝ) :
    Regular L (jumpFix κ L d₀ d₁) ∧ deriv (jumpFix κ L d₀ d₁) = jumpFixD κ L d₀ d₁ ∧
      deriv (deriv (jumpFix κ L d₀ d₁)) = fun x => -κ ^ 2 * jumpFix κ L d₀ d₁ x := by
  have hd : deriv (jumpFix κ L d₀ d₁) = jumpFixD κ L d₀ d₁ :=
    funext fun x => (hasDerivAt_jumpFix hκ L d₀ d₁ x).deriv
  have hdd : deriv (deriv (jumpFix κ L d₀ d₁)) = fun x => -κ ^ 2 * jumpFix κ L d₀ d₁ x := by
    rw [hd]; exact funext fun x => (hasDerivAt_jumpFixD hκ L d₀ d₁ x).deriv
  refine ⟨⟨fun x _ => (hasDerivAt_jumpFix hκ L d₀ d₁ x).differentiableAt, ?_, fun x _ => ?_⟩,
    hd, hdd⟩
  · rw [hd]
    exact (continuous_iff_continuousAt.mpr fun x =>
      (hasDerivAt_jumpFixD hκ L d₀ d₁ x).continuousAt).continuousOn
  · rw [hd]; exact (hasDerivAt_jumpFixD hκ L d₀ d₁ x).differentiableAt

/-- The zero function solves the problem with zero forcing. -/
theorem zero_solves (κ L : ℝ) : Solves κ L (fun _ => 0) (fun _ => 0) := by
  refine ⟨⟨fun x _ => differentiableAt_const _, ?_, fun x _ => ?_⟩, fun x _ => ?_, rfl, ?_⟩
  · simp only [deriv_const']; exact continuousOn_const
  · simp only [deriv_const']; exact differentiableAt_const _
  · simp
  · simp

/-- **The first jump coefficient is attained.**  With `κ > 0`, `sin(κ L / 2) ≠ 0`, and
`κ L / 2 ≥ π / 2`, the candidate `jumpFix κ L d₀ 0` for the zero problem has residual 0 in
`(0, L)`, jumps `d₀` and 0, and differs from the solution 0 by `|d₀| / (2 |sin(κ L / 2)|)` at the
point `L/2 + π/(2κ)` of `[0, L]`. -/
theorem jump0_attained {κ L : ℝ} (hκ : 0 < κ) (hs : sin (κ * L / 2) ≠ 0)
    (hα : π / 2 ≤ κ * L / 2) (d₀ : ℝ) :
    Regular L (jumpFix κ L d₀ 0) ∧
      (∀ x ∈ Ioo 0 L, -deriv (deriv (jumpFix κ L d₀ 0)) x - κ ^ 2 * jumpFix κ L d₀ 0 x - 0 = 0) ∧
      jumpFix κ L d₀ 0 0 - jumpFix κ L d₀ 0 L = d₀ ∧
      deriv (jumpFix κ L d₀ 0) 0 - deriv (jumpFix κ L d₀ 0) L = 0 ∧
      L / 2 + π / (2 * κ) ∈ Icc 0 L ∧
      |jumpFix κ L d₀ 0 (L / 2 + π / (2 * κ)) - 0| = |d₀| / (2 * |sin (κ * L / 2)|) := by
  obtain ⟨hr, hd, hdd⟩ := jumpFix_regular hκ.ne' L d₀ 0
  have hL : 0 < L := by
    by_contra h
    have : κ * L / 2 ≤ 0 := by nlinarith
    linarith [Real.pi_pos]
  refine ⟨hr, fun x _ => by rw [hdd]; ring, ?_, ?_, ⟨by positivity, ?_⟩, ?_⟩
  · unfold jumpFix
    rw [show κ * (0 - L / 2) = -(κ * L / 2) by ring, show κ * (L - L / 2) = κ * L / 2 by ring,
      Real.cos_neg, Real.sin_neg]
    field_simp
    ring
  · rw [hd]
    unfold jumpFixD
    rw [show κ * (0 - L / 2) = -(κ * L / 2) by ring, show κ * (L - L / 2) = κ * L / 2 by ring,
      Real.cos_neg, Real.sin_neg]
    ring
  · have : π / (2 * κ) ≤ L / 2 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith
    linarith
  · unfold jumpFix
    rw [show κ * (L / 2 + π / (2 * κ) - L / 2) = π / 2 by field_simp; ring, Real.sin_pi_div_two,
      Real.cos_pi_div_two]
    rw [show (0 / κ * 0 - d₀ * 1) / (2 * sin (κ * L / 2)) - 0 = -d₀ / (2 * sin (κ * L / 2)) by
      ring, abs_div, abs_neg, abs_mul, abs_two]

/-- **The second jump coefficient is attained.**  With `κ > 0` and `sin(κ L / 2) ≠ 0`, the
candidate `jumpFix κ L 0 d₁` for the zero problem has residual 0 in `(0, L)`, jumps 0 and `d₁`, and
differs from the solution 0 by `|d₁| / (2 κ |sin(κ L / 2)|)` at the midpoint `L / 2`. -/
theorem jump1_attained {κ L : ℝ} (hκ : 0 < κ) (hs : sin (κ * L / 2) ≠ 0) (d₁ : ℝ) :
    Regular L (jumpFix κ L 0 d₁) ∧
      (∀ x ∈ Ioo 0 L, -deriv (deriv (jumpFix κ L 0 d₁)) x - κ ^ 2 * jumpFix κ L 0 d₁ x - 0 = 0) ∧
      jumpFix κ L 0 d₁ 0 - jumpFix κ L 0 d₁ L = 0 ∧
      deriv (jumpFix κ L 0 d₁) 0 - deriv (jumpFix κ L 0 d₁) L = d₁ ∧
      |jumpFix κ L 0 d₁ (L / 2) - 0| = |d₁| / (2 * κ * |sin (κ * L / 2)|) := by
  obtain ⟨hr, hd, hdd⟩ := jumpFix_regular hκ.ne' L 0 d₁
  refine ⟨hr, fun x _ => by rw [hdd]; ring, ?_, ?_, ?_⟩
  · unfold jumpFix
    rw [show κ * (0 - L / 2) = -(κ * L / 2) by ring, show κ * (L - L / 2) = κ * L / 2 by ring,
      Real.cos_neg]
    ring
  · rw [hd]
    unfold jumpFixD
    rw [show κ * (0 - L / 2) = -(κ * L / 2) by ring, show κ * (L - L / 2) = κ * L / 2 by ring,
      Real.cos_neg, Real.sin_neg]
    field_simp
    ring
  · unfold jumpFix
    rw [show κ * (L / 2 - L / 2) = 0 by ring, Real.cos_zero, Real.sin_zero]
    rw [show (d₁ / κ * 1 - 0 * 0) / (2 * sin (κ * L / 2)) - 0 = d₁ / (2 * κ * sin (κ * L / 2)) by
      field_simp; ring, abs_div, abs_mul, abs_mul, abs_two, abs_of_pos hκ]

end Library.Numerics.Helmholtz
