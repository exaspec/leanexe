module

public import Demos.LearnedPerturbation.Proof

@[expose] public section

/-!
The factored form of the coefficients and the forms of the main theorem for a numerical proof.
`A P j i = term P j i 52 1`, `(B P j i m).re = term P j i (72 + m) 33`, and
`(B P j i m).im = term P j i (600 + m) 33` hold for all `j`, `i`, and `m`, the joint row and column
included, since `row` and `col` select the same summands as `A` and `B`; then
`‖B P j i m‖² = term P j i (72 + m) 33 ² + term P j i (600 + m) 33 ²` (`norm_B_sq`).
`perturbation_term` is the main theorem with every coefficient in this form, `perturbation_le` the
same with a constant `K` that bounds the double sum by `4 K`, and `perturbation_sqrt` the main
theorem with the least admissible `H j i = √(Σ_{m < 33} ‖B P j i m‖²)`, which exists for every `P`.
-/

namespace LearnedPerturbation

open Set
open Library.Numerics.Fourier.Fno (par)

theorem select_map {M N : Type*} [AddCommMonoid M] [AddCommMonoid N] (φ : M →+ N) (n : ℕ)
    (f : ℕ → M) : φ (select n f) = select n fun t => φ (f t) := by
  unfold select
  split_ifs
  · exact map_sum φ f _
  · rfl

theorem select_mul_right (n : ℕ) (f : ℕ → ℝ) (y : ℝ) :
    select n f * y = select n fun t => f t * y := by
  unfold select
  split_ifs
  · exact Finset.sum_mul _ _ _
  · rfl

theorem select_mul_left (n : ℕ) (y : ℝ) (f : ℕ → ℝ) :
    y * select n f = select n fun t => y * f t := by
  unfold select
  split_ifs
  · exact Finset.mul_sum _ _ _
  · rfl

/-- The summand of `term` at the channels `c` and `d` for row `t` and column `s`. -/
noncomputable def summand (P : Array Float) (o step t s c d : ℕ) : ℝ :=
  par P (1168 + t) * par P (1128 + 4 * t + c) * par P (o + step * (4 * c + d)) *
    (par P s * par P (16 + 8 * d + s))

theorem term_eq_sum (P : Array Float) (j i o step : ℕ) :
    term P j i o step = ∑ c ∈ Finset.range 4, ∑ d ∈ Finset.range 4,
      select j fun t => select i fun s => summand P o step t s c d := by
  unfold term row col
  refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => ?_
  rw [select_mul_right, select_mul_right]
  congr 1
  funext t
  rw [select_mul_left]
  rfl

theorem a_eq_sum (P : Array Float) (t s : ℕ) :
    a P t s = ∑ c ∈ Finset.range 4, ∑ d ∈ Finset.range 4, summand P 52 1 t s c d := by
  unfold a summand
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [show 52 + 1 * (4 * c + d) = 52 + 4 * c + d by ring]
  ring

theorem b_re_eq_sum (P : Array Float) (t s m : ℕ) :
    (b P t s m).re = ∑ c ∈ Finset.range 4, ∑ d ∈ Finset.range 4, summand P (72 + m) 33 t s c d := by
  unfold b summand
  simp only [Complex.re_sum, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.add_re,
    Complex.add_im, Complex.I_re, Complex.I_im, Complex.mul_im, zero_mul, mul_zero, sub_zero,
    add_zero, one_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => ?_
  rw [show 72 + m + 33 * (4 * c + d) = 72 + 33 * (4 * c + d) + m by ring]
  ring

theorem b_im_eq_sum (P : Array Float) (t s m : ℕ) :
    (b P t s m).im = ∑ c ∈ Finset.range 4, ∑ d ∈ Finset.range 4, summand P (600 + m) 33 t s c d := by
  unfold b summand
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.add_re, Complex.add_im,
    Complex.I_re, Complex.I_im, Complex.im_sum, Complex.mul_im, zero_mul, mul_zero, sub_zero,
    add_zero, one_mul, zero_add, Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => ?_
  rw [show 600 + m + 33 * (4 * c + d) = 600 + 33 * (4 * c + d) + m by ring]
  ring

/-- `A` in factored form. -/
theorem A_eq_term (P : Array Float) (j i : ℕ) : A P j i = term P j i 52 1 := by
  unfold A
  simp only [a_eq_sum, select_sum]
  rw [term_eq_sum]

/-- The real part of `B` in factored form. -/
theorem B_re (P : Array Float) (j i m : ℕ) : (B P j i m).re = term P j i (72 + m) 33 := by
  unfold B
  change Complex.reAddGroupHom (select j fun t => select i fun s => b P t s m) = _
  simp only [select_map]
  change (select j fun t => select i fun s => (b P t s m).re) = _
  simp only [b_re_eq_sum, select_sum]
  rw [term_eq_sum]

/-- The imaginary part of `B` in factored form. -/
theorem B_im (P : Array Float) (j i m : ℕ) : (B P j i m).im = term P j i (600 + m) 33 := by
  unfold B
  change Complex.imAddGroupHom (select j fun t => select i fun s => b P t s m) = _
  simp only [select_map]
  change (select j fun t => select i fun s => (b P t s m).im) = _
  simp only [b_im_eq_sum, select_sum]
  rw [term_eq_sum]

theorem norm_B_sq (P : Array Float) (j i m : ℕ) :
    ‖B P j i m‖ ^ 2 = term P j i (72 + m) 33 ^ 2 + term P j i (600 + m) 33 ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply, B_re, B_im]
  ring

/-- The main theorem with every coefficient in factored form. -/
theorem perturbation_term (P : Array Float) {f g : ℝ → ℝ}
    (hf : ContinuousOn f (Icc 0 1)) (hg : ContinuousOn g (Icc 0 1)) {D : ℝ}
    (hfg : ∀ t ∈ Icc (0 : ℝ) 1, |f t - g t| ≤ D) (H : ℕ → ℕ → ℝ)
    (hH : ∀ j < 9, ∀ i < 9, 0 ≤ H j i ∧
      ∑ m ∈ Finset.range 33, (term P j i (72 + m) 33 ^ 2 + term P j i (600 + m) 33 ^ 2) ≤
        H j i ^ 2)
    {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    |V P f x - V P g x| ≤
      D / 4 * ∑ j ∈ Finset.range 9, ∑ i ∈ Finset.range 9, (|term P j i 52 1| + H j i) := by
  simp only [← A_eq_term]
  exact perturbation P hf hg hfg H (fun j hj i hi => by
    simpa only [norm_B_sq] using hH j hj i hi) hx

/-- The main theorem with a constant `K` whose fourfold bounds the double sum: the outputs differ
by at most `K D`. -/
theorem perturbation_le (P : Array Float) {f g : ℝ → ℝ}
    (hf : ContinuousOn f (Icc 0 1)) (hg : ContinuousOn g (Icc 0 1)) {D : ℝ}
    (hfg : ∀ t ∈ Icc (0 : ℝ) 1, |f t - g t| ≤ D) (H : ℕ → ℕ → ℝ)
    (hH : ∀ j < 9, ∀ i < 9, 0 ≤ H j i ∧
      ∑ m ∈ Finset.range 33, (term P j i (72 + m) 33 ^ 2 + term P j i (600 + m) 33 ^ 2) ≤
        H j i ^ 2)
    {K : ℝ} (hK : ∑ j ∈ Finset.range 9, ∑ i ∈ Finset.range 9, (|term P j i 52 1| + H j i) ≤ 4 * K)
    {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    |V P f x - V P g x| ≤ K * D := by
  have hD : 0 ≤ D := (abs_nonneg _).trans (hfg 0 ⟨le_rfl, zero_le_one⟩)
  calc |V P f x - V P g x| ≤ _ := perturbation_term P hf hg hfg H hH hx
    _ ≤ D / 4 * (4 * K) := mul_le_mul_of_nonneg_left hK (by positivity)
    _ = K * D := by ring

/-- Every `P` admits `H j i = √(Σ_{m < 33} ‖B P j i m‖²)`. -/
theorem perturbation_sqrt (P : Array Float) {f g : ℝ → ℝ}
    (hf : ContinuousOn f (Icc 0 1)) (hg : ContinuousOn g (Icc 0 1)) {D : ℝ}
    (hfg : ∀ t ∈ Icc (0 : ℝ) 1, |f t - g t| ≤ D) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    |V P f x - V P g x| ≤
      D / 4 * ∑ j ∈ Finset.range 9, ∑ i ∈ Finset.range 9,
        (|A P j i| + √(∑ m ∈ Finset.range 33, ‖B P j i m‖ ^ 2)) :=
  perturbation P hf hg hfg _ (fun _ _ _ _ => ⟨Real.sqrt_nonneg _,
    (Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)).ge⟩) hx

end LearnedPerturbation
