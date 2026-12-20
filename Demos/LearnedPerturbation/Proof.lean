module

public import Demos.LearnedPerturbation.Network
public import Demos.LearnedPerturbation.Fourier
public import Demos.LearnedPerturbation.Tanh

@[expose] public section

/-!
The proof of the perturbation theorem.  `opC α β v ζ x = α v + Re Σ_{|k| ≤ 16} β_(k+16) ζ_k e^(2πikx)`
is the map of one combined coefficient `(α, β)` applied to the value `v` and the coefficients `ζ` of
a function; it is linear in `(α, β)` (`opC_wsum_left`, `opC_sum_left`) and in `(v, ζ)`
(`opC_wsum_right`, `opC_sub_right`, `opC_add_right`), and `opC_le` bounds it by `(|α| + H) D` for a
function bounded by `D` on `[0, 1]`, at a point of `[0, 1]`, when `Σ_{m < 33} ‖β_m‖² ≤ H²`.

With `h = f - g` and the first layer's remainders `e_i = rem (p i) (p (8 + i)) f g`, twice each
lifted difference is `p(i) ψ_i` with `ψ_i = h + e_i` (`lifted_sub`).  The biases cancel, the
coefficient is linear on the continuous channels (`coeff_inner_sub`), and the linear maps between
the two tanh layers compose, so `2 p(1168 + j) (pre_j(f) - pre_j(g)) = Σ_{i < 8} opC (a j i) (b j i) ψ_i`
(`two_mul_pre_sub`).  `select` passes through the combined map, so row `j ≤ 8` of these differences
is `opC (A j 8) (B j 8) h + Σ_{i < 8} opC (A j i) (B j i) e_i` (`row_eq`), which is at most
`D Σ_{i ≤ 8} (|A j i| + H j i)` in magnitude.  At the output, `2 (tanh u - tanh v) = (u - v) + η`
with `|η| ≤ |u - v|`, so `4 |V f - V g|` is at most the joint row's magnitude plus the sum of the
magnitudes of the rows `j < 8`.
-/

namespace LearnedPerturbation

open Set MeasureTheory
open Library.Numerics.Fourier.Fno (par)
open Library.Numerics.Fourier.Spectral (spectralSum)
open Library.Numerics.Integration.Fourier (coeff)

/-! ### `select` -/

theorem select_of_ne {M : Type*} [AddCommMonoid M] {n : ℕ} (h : n ≠ 8) (f : ℕ → M) :
    select n f = f n := by
  simp [select, h]

theorem select_eight {M : Type*} [AddCommMonoid M] (f : ℕ → M) :
    select 8 f = ∑ r ∈ Finset.range 8, f r := by
  simp [select]

theorem select_sum {M ι : Type*} [AddCommMonoid M] (n : ℕ) (s : Finset ι) (g : ℕ → ι → M) :
    select n (fun t => ∑ i ∈ s, g t i) = ∑ i ∈ s, select n (fun t => g t i) := by
  unfold select
  split_ifs
  · exact Finset.sum_comm
  · rfl

/-! ### The combined map of one coefficient -/

/-- `Re Σ_{|k| ≤ 16} β_(k+16) ζ_k e^(2πikx)`, the spectral sum of the network's Fourier layer with
period 1. -/
noncomputable def spec (β : ℕ → ℂ) (ζ : ℤ → ℂ) (x : ℝ) : ℝ :=
  (spectralSum 1 16 (fun k => β (k + 16).toNat) ζ 0 x).re

/-- The map of the combined coefficient `(α, β)` on the value `v` and the coefficients `ζ`. -/
noncomputable def opC (α : ℝ) (β : ℕ → ℂ) (v : ℝ) (ζ : ℤ → ℂ) (x : ℝ) : ℝ :=
  α * v + spec β ζ x

theorem spec_wsum_left {ι : Type*} (s : Finset ι) (w : ι → ℝ) (β : ι → ℕ → ℂ) (ζ : ℤ → ℂ)
    (x : ℝ) :
    ∑ n ∈ s, w n * spec (β n) ζ x = spec (fun m => ∑ n ∈ s, (w n : ℂ) * β n m) ζ x := by
  unfold spec spectralSum
  simp only [Finset.sum_mul, Complex.re_sum, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun n _ => ?_
  simp only [mul_assoc, Complex.re_ofReal_mul]

theorem spec_wsum_right {ι : Type*} (s : Finset ι) (w : ι → ℝ) (β : ℕ → ℂ) (ζ : ι → ℤ → ℂ)
    (x : ℝ) :
    ∑ n ∈ s, w n * spec β (ζ n) x = spec β (fun k => ∑ n ∈ s, (w n : ℂ) * ζ n k) x := by
  unfold spec spectralSum
  simp only [Finset.sum_mul, Finset.mul_sum, Complex.re_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun n _ => ?_
  have e : ∀ u v c e : ℂ, u * ((w n : ℂ) * v) * c * e = (w n : ℂ) * (u * v * c * e) := by
    intros
    ring
  rw [e, Complex.re_ofReal_mul]

theorem spec_sub_right (β : ℕ → ℂ) (ζ₁ ζ₂ : ℤ → ℂ) (x : ℝ) :
    spec β ζ₁ x - spec β ζ₂ x = spec β (fun k => ζ₁ k - ζ₂ k) x := by
  unfold spec spectralSum
  rw [← Complex.sub_re, ← Finset.sum_sub_distrib]
  congr 1
  exact Finset.sum_congr rfl fun k _ => by ring

theorem spec_add_right (β : ℕ → ℂ) (ζ₁ ζ₂ : ℤ → ℂ) (x : ℝ) :
    spec β (fun k => ζ₁ k + ζ₂ k) x = spec β ζ₁ x + spec β ζ₂ x := by
  unfold spec spectralSum
  rw [← Complex.add_re, ← Finset.sum_add_distrib]
  congr 1
  exact Finset.sum_congr rfl fun k _ => by ring

theorem opC_wsum_left {ι : Type*} (s : Finset ι) (w : ι → ℝ) (α : ι → ℝ) (β : ι → ℕ → ℂ)
    (v : ℝ) (ζ : ℤ → ℂ) (x : ℝ) :
    ∑ n ∈ s, w n * opC (α n) (β n) v ζ x =
      opC (∑ n ∈ s, w n * α n) (fun m => ∑ n ∈ s, (w n : ℂ) * β n m) v ζ x := by
  unfold opC
  rw [← spec_wsum_left, Finset.sum_mul, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun n _ => by ring

theorem opC_sum_left {ι : Type*} (s : Finset ι) (α : ι → ℝ) (β : ι → ℕ → ℂ) (v : ℝ)
    (ζ : ℤ → ℂ) (x : ℝ) :
    ∑ n ∈ s, opC (α n) (β n) v ζ x = opC (∑ n ∈ s, α n) (fun m => ∑ n ∈ s, β n m) v ζ x := by
  have h := opC_wsum_left s (fun _ => 1) α β v ζ x
  simp only [one_mul, Complex.ofReal_one] at h
  exact h

theorem opC_wsum_right {ι : Type*} (s : Finset ι) (w : ι → ℝ) (α : ℝ) (β : ℕ → ℂ) (v : ι → ℝ)
    (ζ : ι → ℤ → ℂ) (x : ℝ) :
    ∑ n ∈ s, w n * opC α β (v n) (ζ n) x =
      opC α β (∑ n ∈ s, w n * v n) (fun k => ∑ n ∈ s, (w n : ℂ) * ζ n k) x := by
  unfold opC
  rw [← spec_wsum_right, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun n _ => by ring

theorem opC_sub_right (α : ℝ) (β : ℕ → ℂ) (v₁ v₂ : ℝ) (ζ₁ ζ₂ : ℤ → ℂ) (x : ℝ) :
    opC α β v₁ ζ₁ x - opC α β v₂ ζ₂ x = opC α β (v₁ - v₂) (fun k => ζ₁ k - ζ₂ k) x := by
  unfold opC
  rw [← spec_sub_right]
  ring

theorem opC_add_right (α : ℝ) (β : ℕ → ℂ) (v₁ v₂ : ℝ) (ζ₁ ζ₂ : ℤ → ℂ) (x : ℝ) :
    opC α β (v₁ + v₂) (fun k => ζ₁ k + ζ₂ k) x = opC α β v₁ ζ₁ x + opC α β v₂ ζ₂ x := by
  unfold opC
  rw [spec_add_right]
  ring

theorem select_opC (n : ℕ) (α : ℕ → ℝ) (β : ℕ → ℕ → ℂ) (v : ℝ) (ζ : ℤ → ℂ) (x : ℝ) :
    opC (select n α) (fun m => select n fun t => β t m) v ζ x =
      select n fun t => opC (α t) (β t) v ζ x := by
  by_cases h : n = 8
  · subst h
    simp only [select_eight]
    exact (opC_sum_left _ α β v ζ x).symm
  · simp only [select_of_ne h]

/-- The combined map of a function bounded by `D` on `[0, 1]`, at a point of `[0, 1]`. -/
theorem opC_le {φ : ℝ → ℝ} (hφ : IntervalIntegrable φ volume 0 1) {D : ℝ}
    (hD : ∀ t ∈ Icc (0 : ℝ) 1, |φ t| ≤ D) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) (α : ℝ) (β : ℕ → ℂ)
    {H : ℝ} (hH0 : 0 ≤ H) (hH : ∑ m ∈ Finset.range 33, ‖β m‖ ^ 2 ≤ H ^ 2) :
    |opC α β (φ x) (coeff φ 1) x| ≤ (|α| + H) * D := by
  have hs := spectral_re_le one_pos hφ hD 16 β hH0 hH x
  unfold opC spec
  calc |α * φ x + (spectralSum 1 16 (fun k => β (k + 16).toNat) (coeff φ 1) 0 x).re|
      ≤ |α * φ x| + |(spectralSum 1 16 (fun k => β (k + 16).toNat) (coeff φ 1) 0 x).re| :=
        abs_add_le _ _
    _ ≤ |α| * D + H * D := by
        refine add_le_add ?_ hs
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left (hD x hx) (abs_nonneg α)
    _ = (|α| + H) * D := by ring

/-! ### The network's differences -/

section Differences

variable (P : Array Float) (f g : ℝ → ℝ)

/-- `ψ_i = (f - g) + e_i`, with the first layer's remainder `e_i`. -/
noncomputable def psi (i : ℕ) (t : ℝ) : ℝ :=
  f t - g t + rem (par P i) (par P (8 + i)) f g t

/-- The weight of lifted channel `i` in input channel `d` of the Fourier layer, with the factor
`p(i)/2` of `lifted_sub`. -/
noncomputable def wt (d i : ℕ) : ℝ := par P (16 + 8 * d + i) * (par P i / 2)

theorem lifted_sub (i : ℕ) (t : ℝ) :
    lifted P f i t - lifted P g i t = par P i / 2 * psi P f g i t := by
  have h := two_mul_tanh_sub_eq (par P i) (par P (8 + i)) f g t
  unfold lifted psi
  linarith

theorem inner_sub (d : ℕ) (t : ℝ) :
    inner P f d t - inner P g d t = ∑ i ∈ Finset.range 8, wt P d i * psi P f g i t := by
  unfold inner
  rw [add_sub_add_right_eq_sub, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← mul_sub, lifted_sub]
  unfold wt
  ring

theorem pre_sub (j : ℕ) (x : ℝ) :
    pre P f j x - pre P g j x =
      ∑ c ∈ Finset.range 4, par P (1128 + 4 * j + c) * (fourier P f c x - fourier P g c x) := by
  unfold pre
  rw [add_sub_add_right_eq_sub, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun c _ => by ring

variable {P f g}

theorem intervalIntegrable_of_continuousOn {u : ℝ → ℝ} (hu : ContinuousOn u (Icc 0 1)) :
    IntervalIntegrable u volume 0 1 :=
  ContinuousOn.intervalIntegrable (by rw [uIcc_of_le zero_le_one]; exact hu)

theorem continuousOn_lifted (hf : ContinuousOn f (Icc 0 1)) (i : ℕ) :
    ContinuousOn (lifted P f i) (Icc 0 1) :=
  continuous_tanh.comp_continuousOn ((continuousOn_const.mul hf).add continuousOn_const)

theorem continuousOn_inner (hf : ContinuousOn f (Icc 0 1)) (d : ℕ) :
    ContinuousOn (inner P f d) (Icc 0 1) :=
  (continuousOn_finsetSum _ fun i _ => continuousOn_const.mul (continuousOn_lifted hf i)).add
    continuousOn_const

theorem continuousOn_psi (hf : ContinuousOn f (Icc 0 1)) (hg : ContinuousOn g (Icc 0 1))
    (i : ℕ) : ContinuousOn (psi P f g i) (Icc 0 1) :=
  (hf.sub hg).add (continuousOn_rem hf hg)

theorem coeff_inner_sub (hf : ContinuousOn f (Icc 0 1)) (hg : ContinuousOn g (Icc 0 1)) (d : ℕ)
    (k : ℤ) :
    coeff (inner P f d) 1 k - coeff (inner P g d) 1 k =
      ∑ i ∈ Finset.range 8, (wt P d i : ℂ) * coeff (psi P f g i) 1 k := by
  rw [← coeff_sub (intervalIntegrable_of_continuousOn (continuousOn_inner hf d))
    (intervalIntegrable_of_continuousOn (continuousOn_inner hg d)),
    show (fun s => inner P f d s - inner P g d s) =
      fun s => ∑ i ∈ Finset.range 8, wt P d i * psi P f g i s from funext (inner_sub P f g d),
    coeff_sum _ fun i _ =>
      (intervalIntegrable_of_continuousOn (continuousOn_psi hf hg i)).const_mul _]
  exact Finset.sum_congr rfl fun i _ => coeff_const_mul _ _ _ _

theorem fourier_sub (hf : ContinuousOn f (Icc 0 1)) (hg : ContinuousOn g (Icc 0 1)) (c : ℕ)
    (x : ℝ) :
    fourier P f c x - fourier P g c x =
      ∑ d ∈ Finset.range 4, ∑ i ∈ Finset.range 8,
        wt P d i * opC (par P (52 + 4 * c + d)) (mult P c d) (psi P f g i x)
          (coeff (psi P f g i) 1) x := by
  unfold fourier
  rw [add_sub_add_right_eq_sub, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [opC_wsum_right, ← inner_sub,
    show (fun k => ∑ i ∈ Finset.range 8, (wt P d i : ℂ) * coeff (psi P f g i) 1 k) =
      fun k => coeff (inner P f d) 1 k - coeff (inner P g d) 1 k from
      funext fun k => (coeff_inner_sub hf hg d k).symm,
    ← opC_sub_right]
  rfl

/-- The double sum over the channels `c` and `d` of the Fourier layer passes through `opC`. -/
theorem opC_double (w α : ℕ → ℕ → ℝ) (β : ℕ → ℕ → ℕ → ℂ) (v : ℝ) (ζ : ℤ → ℂ) (x : ℝ) :
    ∑ c ∈ Finset.range 4, ∑ d ∈ Finset.range 4, w c d * opC (α c d) (β c d) v ζ x =
      opC (∑ c ∈ Finset.range 4, ∑ d ∈ Finset.range 4, w c d * α c d)
        (fun m => ∑ c ∈ Finset.range 4, ∑ d ∈ Finset.range 4, (w c d : ℂ) * β c d m) v ζ x := by
  simp only [opC_wsum_left]
  exact opC_sum_left _ _ _ v ζ x

/-- Twice the change of row `j` before the second tanh, weighted by the projection's weight, is the
sum over the lifted channels of the paths' combined maps of `ψ_i`. -/
theorem two_mul_pre_sub (hf : ContinuousOn f (Icc 0 1)) (hg : ContinuousOn g (Icc 0 1)) (j : ℕ)
    (x : ℝ) :
    2 * par P (1168 + j) * (pre P f j x - pre P g j x) =
      ∑ i ∈ Finset.range 8,
        opC (a P j i) (b P j i) (psi P f g i x) (coeff (psi P f g i) 1) x := by
  set w : ℕ → ℕ → ℕ → ℝ := fun i c d => 2 * par P (1168 + j) * par P (1128 + 4 * j + c) * wt P d i
  have ha : ∀ i, a P j i = ∑ c ∈ Finset.range 4, ∑ d ∈ Finset.range 4,
      w i c d * par P (52 + 4 * c + d) := fun i => by
    unfold a
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun d _ => ?_
    simp only [w, wt]
    ring
  have hb : ∀ i, b P j i = fun m => ∑ c ∈ Finset.range 4, ∑ d ∈ Finset.range 4,
      (w i c d : ℂ) * mult P c d m := fun i => by
    funext m
    unfold b
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun d _ => ?_
    simp only [w, wt, mult]
    push_cast
    ring
  rw [pre_sub]
  simp only [fourier_sub hf hg, ha, hb, ← opC_double]
  conv_rhs => rw [Finset.sum_comm]
  conv_rhs => arg 2; ext c; rw [Finset.sum_comm]
  conv_lhs => simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ =>
    Finset.sum_congr rfl fun i _ => ?_
  simp only [w]
  ring

theorem A_of_lt (P : Array Float) (j : ℕ) {i : ℕ} (hi : i < 8) :
    A P j i = select j fun t => a P t i := by
  unfold A
  simp only [select_of_ne (show i ≠ 8 by omega)]

theorem B_of_lt (P : Array Float) (j : ℕ) {i : ℕ} (hi : i < 8) :
    B P j i = fun m => select j fun t => b P t i m := by
  funext m
  unfold B
  simp only [select_of_ne (show i ≠ 8 by omega)]

theorem A_joint_col (P : Array Float) (j : ℕ) : A P j 8 = ∑ s ∈ Finset.range 8, A P j s := by
  unfold A
  simp only [select_eight, select_sum]
  refine Finset.sum_congr rfl fun s hs => ?_
  simp only [select_of_ne (show s ≠ 8 by simp at hs; omega)]

theorem B_joint_col (P : Array Float) (j m : ℕ) :
    B P j 8 m = ∑ s ∈ Finset.range 8, B P j s m := by
  unfold B
  simp only [select_eight, select_sum]
  refine Finset.sum_congr rfl fun s hs => ?_
  simp only [select_of_ne (show s ≠ 8 by simp at hs; omega)]

/-- Row `j` of the weighted changes before the second tanh, for `j < 8` the row itself and for
`j = 8` their sum. -/
theorem row_eq (hf : ContinuousOn f (Icc 0 1)) (hg : ContinuousOn g (Icc 0 1)) (j : ℕ) (x : ℝ) :
    (select j fun t => 2 * par P (1168 + t) * (pre P f t x - pre P g t x)) =
      opC (A P j 8) (B P j 8) (f x - g x) (coeff (fun t => f t - g t) 1) x +
        ∑ i ∈ Finset.range 8, opC (A P j i) (B P j i)
          (rem (par P i) (par P (8 + i)) f g x)
          (coeff (rem (par P i) (par P (8 + i)) f g) 1) x := by
  have hh := intervalIntegrable_of_continuousOn (hf.sub hg)
  have hpsi : ∀ i, opC (A P j i) (B P j i) (psi P f g i x) (coeff (psi P f g i) 1) x =
      opC (A P j i) (B P j i) (f x - g x) (coeff (fun t => f t - g t) 1) x +
        opC (A P j i) (B P j i) (rem (par P i) (par P (8 + i)) f g x)
          (coeff (rem (par P i) (par P (8 + i)) f g) 1) x := fun i => by
    rw [← opC_add_right]
    congr 1
    funext k
    exact coeff_add hh (intervalIntegrable_of_continuousOn (continuousOn_rem hf hg)) k
  simp only [two_mul_pre_sub hf hg, select_sum]
  rw [show (∑ i ∈ Finset.range 8, select j fun t =>
        opC (a P t i) (b P t i) (psi P f g i x) (coeff (psi P f g i) 1) x) =
      ∑ i ∈ Finset.range 8, opC (A P j i) (B P j i) (psi P f g i x) (coeff (psi P f g i) 1) x from
    Finset.sum_congr rfl fun i hi => by
      rw [A_of_lt P j (Finset.mem_range.mp hi), B_of_lt P j (Finset.mem_range.mp hi), select_opC]]
  simp only [hpsi, Finset.sum_add_distrib, opC_sum_left, ← A_joint_col, ← B_joint_col]

end Differences

/-! ### The main theorem -/

/-- **Uniform perturbation bound of the continuous learned operator.**  For inputs `f` and `g`
continuous on `[0, 1]` that differ by at most `D` there, which forces `D ≥ 0`, and any `H` with
`H j i ≥ 0` and `Σ_{m < 33} ‖B P j i m‖² ≤ (H j i)²` for `j, i ≤ 8`, the outputs differ by at most
`D/4 Σ_{j ≤ 8} Σ_{i ≤ 8} (|A P j i| + H j i)` at every point of `[0, 1]`. -/
theorem perturbation (P : Array Float) {f g : ℝ → ℝ}
    (hf : ContinuousOn f (Icc 0 1)) (hg : ContinuousOn g (Icc 0 1)) {D : ℝ}
    (hfg : ∀ t ∈ Icc (0 : ℝ) 1, |f t - g t| ≤ D) (H : ℕ → ℕ → ℝ)
    (hH : ∀ j < 9, ∀ i < 9, 0 ≤ H j i ∧ ∑ m ∈ Finset.range 33, ‖B P j i m‖ ^ 2 ≤ H j i ^ 2)
    {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    |V P f x - V P g x| ≤
      D / 4 * ∑ j ∈ Finset.range 9, ∑ i ∈ Finset.range 9, (|A P j i| + H j i) := by
  set T : ℕ → ℝ := fun t => 2 * par P (1168 + t) * (pre P f t x - pre P g t x)
  have hrow : ∀ j < 9, |select j T| ≤ D * ∑ i ∈ Finset.range 9, (|A P j i| + H j i) := by
    intro j hj
    rw [row_eq hf hg j x]
    have h8 := opC_le (intervalIntegrable_of_continuousOn (hf.sub hg)) hfg hx (A P j 8) (B P j 8)
      (hH j hj 8 (by norm_num)).1 (hH j hj 8 (by norm_num)).2
    have hi : ∀ i ∈ Finset.range 8, |opC (A P j i) (B P j i)
        (rem (par P i) (par P (8 + i)) f g x) (coeff (rem (par P i) (par P (8 + i)) f g) 1) x| ≤
        (|A P j i| + H j i) * D := fun i hi => by
      have hi9 : i < 9 := by simp at hi; omega
      exact opC_le (intervalIntegrable_of_continuousOn (continuousOn_rem hf hg))
        (fun t ht => (abs_rem_le _ _ f g t).trans (hfg t ht)) hx _ _ (hH j hj i hi9).1
        (hH j hj i hi9).2
    calc _ ≤ _ := abs_add_le _ _
      _ ≤ (|A P j 8| + H j 8) * D + ∑ i ∈ Finset.range 8, (|A P j i| + H j i) * D :=
          add_le_add h8 ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum hi))
      _ = D * ∑ i ∈ Finset.range 9, (|A P j i| + H j i) := by
          rw [Finset.sum_range_succ _ 8, ← Finset.sum_mul]
          ring
  have hη : ∀ j ∈ Finset.range 8, |2 * par P (1168 + j) *
      (2 * (Real.tanh (pre P f j x) - Real.tanh (pre P g j x)) - (pre P f j x - pre P g j x))| ≤
      |select j T| := fun j hj => by
    rw [select_of_ne (show j ≠ 8 by simp at hj; omega)]
    simp only [T, abs_mul]
    exact mul_le_mul_of_nonneg_left (tanh_sub _ _) (by positivity)
  have h4 : 4 * (V P f x - V P g x) = select 8 T + ∑ j ∈ Finset.range 8, 2 * par P (1168 + j) *
      (2 * (Real.tanh (pre P f j x) - Real.tanh (pre P g j x)) - (pre P f j x - pre P g j x)) := by
    rw [V_eq, V_eq, select_eight, ← Finset.sum_add_distrib, add_sub_add_right_eq_sub,
      ← Finset.sum_sub_distrib, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by simp only [T]; ring
  have hD : D * ∑ j ∈ Finset.range 9, ∑ i ∈ Finset.range 9, (|A P j i| + H j i) =
      ∑ j ∈ Finset.range 9, D * ∑ i ∈ Finset.range 9, (|A P j i| + H j i) := Finset.mul_sum _ _ _
  have hsum : |4 * (V P f x - V P g x)| ≤
      D * ∑ j ∈ Finset.range 9, ∑ i ∈ Finset.range 9, (|A P j i| + H j i) := by
    rw [h4, hD, Finset.sum_range_succ _ 8]
    calc _ ≤ |select 8 T| + ∑ j ∈ Finset.range 8, |2 * par P (1168 + j) *
          (2 * (Real.tanh (pre P f j x) - Real.tanh (pre P g j x)) -
            (pre P f j x - pre P g j x))| :=
          (abs_add_le _ _).trans (add_le_add le_rfl (Finset.abs_sum_le_sum_abs _ _))
      _ ≤ D * ∑ i ∈ Finset.range 9, (|A P 8 i| + H 8 i) +
          ∑ j ∈ Finset.range 8, D * ∑ i ∈ Finset.range 9, (|A P j i| + H j i) := by
          refine add_le_add (hrow 8 (by norm_num)) (Finset.sum_le_sum fun j hj => ?_)
          exact (hη j hj).trans (hrow j (by simp at hj; omega))
      _ = _ := add_comm _ _
  rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)] at hsum
  linarith

end LearnedPerturbation
