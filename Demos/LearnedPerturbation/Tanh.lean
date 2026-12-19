module

public import Library.Numerics.Interval.Relaxation.RealProof

@[expose] public section

/-!
Facts of tanh for the perturbation theorem.  tanh is nondecreasing and 1-Lipschitz
(`tanh_sub_bounds`), from the library's monotonicity of `tanh z - α z` for `α = 0` and `α = 1`, so
`2 (tanh u - tanh v) = (u - v) + η` with `|η| ≤ |u - v|` (`tanh_sub`).  The first layer applies this
to `u = p f(t) + q` and `v = p g(t) + q`: twice the difference of the lifted channels is
`p (f(t) - g(t) + e(t))` with the remainder `e = rem p q f g`, which is 0 for `p = 0`, satisfies
`|e(t)| ≤ |f(t) - g(t)|`, and is continuous wherever `f` and `g` are.  `sub_cube_le_tanh`,
`y - y³ ≤ tanh y` for `y ≥ 0`, serves the example of a sharp factor.
-/

namespace LearnedPerturbation

open Set
open Library.Numerics.Interval.Relaxation (gap_monotoneOn gap_antitoneOn hasDerivAt_tanh')

theorem continuous_tanh : Continuous Real.tanh :=
  continuous_iff_continuousAt.2 fun x => (hasDerivAt_tanh' x).continuousAt

/-- For `v ≤ u`, `0 ≤ tanh u - tanh v ≤ u - v`. -/
theorem tanh_sub_bounds {u v : ℝ} (h : v ≤ u) :
    0 ≤ Real.tanh u - Real.tanh v ∧ Real.tanh u - Real.tanh v ≤ u - v := by
  have hm := gap_monotoneOn (α := 0) (a := v) (b := u) fun z _ _ => by
    linarith [Real.tanh_sq_lt_one z]
  have ha := gap_antitoneOn (α := 1) (a := v) (b := u) fun z _ _ => by
    nlinarith [sq_nonneg (Real.tanh z)]
  have m := hm ⟨le_rfl, h⟩ ⟨h, le_rfl⟩ h
  have n := ha ⟨le_rfl, h⟩ ⟨h, le_rfl⟩ h
  simp only [zero_mul, sub_zero, one_mul] at m n
  constructor <;> linarith

/-- `2 (tanh u - tanh v)` differs from `u - v` by at most `|u - v|`. -/
theorem tanh_sub (u v : ℝ) : |2 * (Real.tanh u - Real.tanh v) - (u - v)| ≤ |u - v| := by
  rcases le_total v u with h | h
  · obtain ⟨h0, h1⟩ := tanh_sub_bounds h
    rw [abs_of_nonneg (sub_nonneg.mpr h), abs_le]
    constructor <;> linarith
  · obtain ⟨h0, h1⟩ := tanh_sub_bounds h
    rw [abs_of_nonpos (sub_nonpos.mpr h), abs_le]
    constructor <;> linarith

theorem tanh_nonneg {y : ℝ} (hy : 0 ≤ y) : 0 ≤ Real.tanh y := by
  simpa [Real.tanh_zero] using (tanh_sub_bounds hy).1

theorem tanh_le_self {y : ℝ} (hy : 0 ≤ y) : Real.tanh y ≤ y := by
  simpa [Real.tanh_zero] using (tanh_sub_bounds hy).2

/-- `y - y³ ≤ tanh y` for `y ≥ 0`. -/
theorem sub_cube_le_tanh {y : ℝ} (hy : 0 ≤ y) : y - y ^ 3 ≤ Real.tanh y := by
  have hm := gap_monotoneOn (α := 1 - y ^ 2) (a := 0) (b := y) fun z hz0 hzy => by
    have h0 := tanh_nonneg hz0
    have h2 : Real.tanh z ≤ y := (tanh_le_self hz0).trans hzy
    have := mul_le_mul h2 h2 h0 hy
    nlinarith
  have m := hm ⟨le_rfl, hy⟩ ⟨hy, le_rfl⟩ hy
  simp only [Real.tanh_zero, mul_zero, sub_zero] at m
  nlinarith

/-! ### The first layer -/

/-- The remainder of the first layer:
`(2 (tanh (p f(t) + q) - tanh (p g(t) + q)) - p (f(t) - g(t))) / p`, and 0 for `p = 0`. -/
noncomputable def rem (p q : ℝ) (f g : ℝ → ℝ) (t : ℝ) : ℝ :=
  if p = 0 then 0
  else (2 * (Real.tanh (p * f t + q) - Real.tanh (p * g t + q)) - p * (f t - g t)) / p

theorem two_mul_tanh_sub_eq (p q : ℝ) (f g : ℝ → ℝ) (t : ℝ) :
    2 * (Real.tanh (p * f t + q) - Real.tanh (p * g t + q)) = p * (f t - g t + rem p q f g t) := by
  unfold rem
  split_ifs with hp
  · subst hp
    simp
  · field_simp
    ring

theorem abs_rem_le (p q : ℝ) (f g : ℝ → ℝ) (t : ℝ) : |rem p q f g t| ≤ |f t - g t| := by
  unfold rem
  split_ifs with hp
  · simp
  · rw [abs_div, div_le_iff₀ (abs_pos.mpr hp)]
    have h := tanh_sub (p * f t + q) (p * g t + q)
    rw [show p * f t + q - (p * g t + q) = p * (f t - g t) by ring, abs_mul] at h
    linarith

theorem continuousOn_rem {p q : ℝ} {f g : ℝ → ℝ} {s : Set ℝ} (hf : ContinuousOn f s)
    (hg : ContinuousOn g s) : ContinuousOn (rem p q f g) s := by
  unfold rem
  by_cases hp : p = 0
  · simp only [hp, ↓reduceIte]
    exact continuousOn_const
  · simp only [hp, ↓reduceIte]
    have tf : ContinuousOn (fun t => Real.tanh (p * f t + q)) s :=
      continuous_tanh.comp_continuousOn ((continuousOn_const.mul hf).add continuousOn_const)
    have tg : ContinuousOn (fun t => Real.tanh (p * g t + q)) s :=
      continuous_tanh.comp_continuousOn ((continuousOn_const.mul hg).add continuousOn_const)
    exact ((continuousOn_const.mul (tf.sub tg)).sub (continuousOn_const.mul (hf.sub hg))).div_const p

end LearnedPerturbation
