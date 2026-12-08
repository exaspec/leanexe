module

public import Library.Numerics.Interval.Jets.SharpSpec
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section

/-!
The range of the second-derivative factor of `tanh` over an interval `[a, b]` of `[-1, 1]`.
`curvOf t = 2t³ - 2t` satisfies `curvOf t - curvOf s = 2(t - s)(t² + ts + s² - 1)`, so it increases
on `[-1, -c]` and `[c, 1]` and decreases on `[-c, c]`, where `c = √(1/3)`; its least value on
`[a, b]` lies at an end unless `c` lies in `[a, b]`, and its greatest at an end unless `-c` does.
On all of `[-1, 1]` it lies within `±4c/3`, from `curvOf t + 4c/3 = 2(t - c)²(t + 2c)` and
`4c/3 - curvOf t = 2(t + c)²(2c - t)`.
-/

namespace Library.Numerics.Interval.Jets

/-- `√(1/3)`, the critical point of `curvOf` in `(0, 1)`. -/
noncomputable def crit : ℝ := Real.sqrt (1 / 3)

/-- `4/(3√3) = 4 crit / 3`, the largest value of `curvOf` on `[-1, 1]`. -/
noncomputable def peak : ℝ := 4 * crit / 3

theorem crit_pos : 0 < crit := Real.sqrt_pos.mpr (by norm_num)

theorem crit_sq : crit ^ 2 = 1 / 3 := Real.sq_sqrt (by norm_num)

theorem crit_le_one : crit ≤ 1 := by nlinarith [crit_sq, crit_pos]

theorem curvOf_sub (t s : ℝ) : curvOf t - curvOf s = 2 * (t - s) * (t ^ 2 + t * s + s ^ 2 - 1) := by
  unfold curvOf; ring

theorem curvOf_neg (t : ℝ) : curvOf (-t) = -curvOf t := by unfold curvOf; ring

theorem curvOf_crit : curvOf crit = -peak := by
  have h := crit_sq
  unfold curvOf peak
  linear_combination (2 * crit) * h

theorem curvOf_ge_neg_peak {t : ℝ} (h1 : -1 ≤ t) : -peak ≤ curvOf t := by
  have hc := crit_sq
  have hp := crit_pos
  have key : curvOf t + peak = 2 * (t - crit) ^ 2 * (t + 2 * crit) := by
    unfold curvOf peak
    linear_combination (6 * t - 4 * crit) * hc
  have : 0 ≤ 2 * (t - crit) ^ 2 * (t + 2 * crit) := by
    have : 0 ≤ t + 2 * crit := by nlinarith
    positivity
  linarith

theorem curvOf_le_peak {t : ℝ} (h2 : t ≤ 1) : curvOf t ≤ peak := by
  have h := curvOf_ge_neg_peak (t := -t) (by linarith)
  rw [curvOf_neg] at h
  linarith

theorem slopeOf_le_one (t : ℝ) : slopeOf t ≤ 1 := by unfold slopeOf; nlinarith [sq_nonneg t]

/-- On `[a, b]` within `[-1, 1]` without `crit`, `curvOf` is at least its value at one of the
ends. -/
theorem curvOf_ge_min {a b t : ℝ} (ha1 : -1 ≤ a) (ha : a ≤ t) (hb : t ≤ b)
    (hc : b < crit ∨ crit < a) : min (curvOf a) (curvOf b) ≤ curvOf t := by
  have hc2 := crit_sq
  have hcp := crit_pos
  rcases hc with hlt | hgt
  · rcases le_total t (-crit) with ht | ht
    · have hd := curvOf_sub t a
      have h1 : 0 ≤ t ^ 2 + t * a + a ^ 2 - 1 := by nlinarith
      have h2 : 0 ≤ t - a := by linarith
      have : 0 ≤ curvOf t - curvOf a := by rw [hd]; positivity
      exact (min_le_left _ _).trans (by linarith)
    · have hd := curvOf_sub t b
      have h1 : t ^ 2 + t * b + b ^ 2 - 1 ≤ 0 := by nlinarith
      have h2 : t - b ≤ 0 := by linarith
      have : 0 ≤ curvOf t - curvOf b := by rw [hd]; nlinarith
      exact (min_le_right _ _).trans (by linarith)
  · have hd := curvOf_sub t a
    have h1 : 0 ≤ t ^ 2 + t * a + a ^ 2 - 1 := by nlinarith
    have h2 : 0 ≤ t - a := by linarith
    have : 0 ≤ curvOf t - curvOf a := by rw [hd]; positivity
    exact (min_le_left _ _).trans (by linarith)

/-- On `[a, b]` within `[-1, 1]` without `-crit`, `curvOf` is at most its value at one of the
ends. -/
theorem curvOf_le_max {a b t : ℝ} (hb1 : b ≤ 1) (ha : a ≤ t) (hb : t ≤ b)
    (hc : b < -crit ∨ -crit < a) : curvOf t ≤ max (curvOf a) (curvOf b) := by
  have h := curvOf_ge_min (a := -b) (b := -a) (t := -t) (by linarith) (by linarith) (by linarith)
    (by rcases hc with h | h
        · right; linarith
        · left; linarith)
  rw [curvOf_neg, curvOf_neg, curvOf_neg] at h
  rcases le_total (curvOf a) (curvOf b) with hab | hab
  · rw [max_eq_right hab]
    rw [min_eq_left (by linarith : -curvOf b ≤ -curvOf a)] at h
    linarith
  · rw [max_eq_left hab]
    rw [min_eq_right (by linarith : -curvOf a ≤ -curvOf b)] at h
    linarith

/-- `curvOf` changes by at most `4 |t - s|` on `[-1, 1]`. -/
theorem curvOf_lipschitz {t s : ℝ} (ht : |t| ≤ 1) (hs : |s| ≤ 1) :
    |curvOf t - curvOf s| ≤ 4 * |t - s| := by
  rw [curvOf_sub, abs_mul, abs_mul]
  have ht2 := abs_le.mp ht
  have hs2 := abs_le.mp hs
  have : |t ^ 2 + t * s + s ^ 2 - 1| ≤ 2 := by
    rw [abs_le]; constructor <;> nlinarith
  have h0 := abs_nonneg (t - s)
  rw [abs_two]
  nlinarith

/-- A point of `[a, b]` within `δ` of `crit` when `[a, b]` meets `[crit - δ, crit + δ]`. -/
theorem near_crit {a b x δ : ℝ} (hδ : 0 ≤ δ) (hab : a ≤ b) (h1 : a ≤ x + δ) (h2 : x - δ ≤ b) :
    ∃ t ∈ Set.Icc a b, |t - x| ≤ δ := by
  refine ⟨max a (min x b), ⟨le_max_left _ _, max_le hab (min_le_right _ _)⟩, ?_⟩
  have m1 : x - δ ≤ min x b := le_min (by linarith [h1, h2, hab]) h2
  have m2 : min x b ≤ x := min_le_left _ _
  have m3 : min x b ≤ max a (min x b) := le_max_right _ _
  have m4 : max a (min x b) ≤ x + δ := max_le h1 (by linarith [h1, h2, hab])
  rw [abs_le]
  constructor <;> linarith

end Library.Numerics.Interval.Jets
