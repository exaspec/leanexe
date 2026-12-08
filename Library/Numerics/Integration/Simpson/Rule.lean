module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.Deriv.Shift
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

@[expose] public section

/-!
Simpson's rule on one cell and on a mesh, with its remainder from a bound on the fourth derivative.

On `[a, b]` with midpoint `c` and half-width `t`, the error of the rule as a function of the
half-width, `E(s) = ∫_{c-s}^{c+s} f - (s/3) (f(c - s) + 4 f(c) + f(c + s))`, vanishes with its
first two derivatives at `s = 0`, and its third derivative is `-(s/3) (f'''(c + s) - f'''(c - s))`.
When `f'''` is `M`-Lipschitz, the third derivative is at most `(2/3) M s²` in magnitude, and three
integrations from 0 give `|E(t)| ≤ M t⁵ / 90 = M (b - a)⁵ / 2880` (`simpson_lip`).  Each
integration is Mathlib's fencing theorem `image_norm_le_of_norm_deriv_right_le_deriv_boundary`
(`fence`).  A bound `M` on `|f⁗|` makes `f'''` `M`-Lipschitz by the mean value theorem
(`simpson_remainder`).  The hypotheses ask for derivatives only inside the cell and continuity of
`f` on the closed cell, with `f'` and `f''` extended continuously to its ends, which the bound on
`f⁗` makes possible, so an integrand that is smooth on each cell of a mesh need not be
differentiable at the mesh's points (`simpson_mesh`).
-/

namespace Library.Numerics.Integration.Simpson

open MeasureTheory Set

/-- **Fencing.**  A function that vanishes at 0 and whose derivative on `[0, t)` is at most
`K s^k` in magnitude is at most `K s^(k+1) / (k + 1)` in magnitude on `[0, t]`. -/
theorem fence {G G' : ℝ → ℝ} {t K : ℝ} {k : ℕ} (hG : ContinuousOn G (Icc 0 t))
    (hd : ∀ s ∈ Ico 0 t, HasDerivAt G (G' s) s) (h0 : G 0 = 0)
    (hb : ∀ s ∈ Ico 0 t, |G' s| ≤ K * s ^ k) :
    ∀ s ∈ Icc 0 t, |G s| ≤ K * s ^ (k + 1) / (k + 1) := by
  have hB : ∀ x, HasDerivAt (fun s : ℝ => K * s ^ (k + 1) / (k + 1)) (K * x ^ k) x := fun x => by
    have h := ((hasDerivAt_pow (k + 1) x).const_mul K).div_const ((k : ℝ) + 1)
    convert h using 1
    have : ((k : ℝ) + 1) ≠ 0 := by positivity
    push_cast
    field_simp
  intro s hs
  have := image_norm_le_of_norm_deriv_right_le_deriv_boundary (f := G) (f' := G')
    (B := fun s : ℝ => K * s ^ (k + 1) / (k + 1)) (B' := fun x => K * x ^ k) hG
    (fun x hx => (hd x hx).hasDerivWithinAt) (by simp [h0]) hB
    (fun x hx => by simpa [Real.norm_eq_abs] using hb x hx) hs
  simpa [Real.norm_eq_abs] using this

/-- The primitive `x ↦ ∫ₐˣ f` of a function continuous on `[a, b]` has the derivative `f x` at
each `x` of `(a, b)` where `f` is continuous. -/
theorem primitive_hasDerivAt {f : ℝ → ℝ} {a b x : ℝ} (cf : ContinuousOn f (Icc a b))
    (hx : x ∈ Ioo a b) (hc : ContinuousAt f x) :
    HasDerivAt (fun u => ∫ v in a..u, f v) (f x) x := by
  refine intervalIntegral.integral_hasDerivAt_right ?_ ?_ hc
  · refine (cf.mono ?_).intervalIntegrable
    rw [uIcc_of_le hx.1.le]
    exact Icc_subset_Icc le_rfl hx.2.le
  · exact (cf.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo x hx

/-- **Simpson's rule with a Lipschitz third derivative.**  For `f` continuous on `[a, b]` with
derivatives `f₁`, `f₂`, `f₃` on `(a, b)`, `f₁` and `f₂` continuous on `[a, b]`, and `f₃`
`M`-Lipschitz on `(a, b)`, the rule `(b - a)/6 (f(a) + 4 f((a + b)/2) + f(b))` is within
`M (b - a)⁵ / 2880` of `∫ₐᵇ f`. -/
theorem simpson_lip {f f₁ f₂ f₃ : ℝ → ℝ} {a b M : ℝ} (hab : a ≤ b)
    (cf : ContinuousOn f (Icc a b)) (cf₁ : ContinuousOn f₁ (Icc a b))
    (cf₂ : ContinuousOn f₂ (Icc a b)) (d₀ : ∀ x ∈ Ioo a b, HasDerivAt f (f₁ x) x)
    (d₁ : ∀ x ∈ Ioo a b, HasDerivAt f₁ (f₂ x) x) (d₂ : ∀ x ∈ Ioo a b, HasDerivAt f₂ (f₃ x) x)
    (hL : ∀ x ∈ Ioo a b, ∀ y ∈ Ioo a b, |f₃ x - f₃ y| ≤ M * |x - y|) :
    |(∫ x in a..b, f x) - (b - a) / 6 * (f a + 4 * f ((a + b) / 2) + f b)| ≤
      M * (b - a) ^ 5 / 2880 := by
  rcases hab.eq_or_lt with rfl | hlt
  · simp
  set c := (a + b) / 2 with hc
  set t := (b - a) / 2 with ht
  have ht0 : 0 < t := by rw [ht]; linarith
  have hp : ∀ s ∈ Ico 0 t, c + s ∈ Ioo a b := fun s hs => ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hm : ∀ s ∈ Ico 0 t, c - s ∈ Ioo a b := fun s hs => ⟨by linarith [hs.2], by linarith [hs.1]⟩
  have hpc : ∀ s ∈ Icc 0 t, c + s ∈ Icc a b := fun s hs => ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hmc : ∀ s ∈ Icc 0 t, c - s ∈ Icc a b := fun s hs => ⟨by linarith [hs.2], by linarith [hs.1]⟩
  have mp : MapsTo (fun s => c + s) (Icc 0 t) (Icc a b) := fun s hs => hpc s hs
  have mm : MapsTo (fun s => c - s) (Icc 0 t) (Icc a b) := fun s hs => hmc s hs
  have cp : ∀ {g : ℝ → ℝ}, ContinuousOn g (Icc a b) → ContinuousOn (fun s => g (c + s)) (Icc 0 t) :=
    fun hg => hg.comp (continuousOn_const.add continuousOn_id) mp
  have cm : ∀ {g : ℝ → ℝ}, ContinuousOn g (Icc a b) → ContinuousOn (fun s => g (c - s)) (Icc 0 t) :=
    fun hg => hg.comp (continuousOn_const.sub continuousOn_id) mm
  have dp : ∀ {g g' : ℝ → ℝ}, (∀ x ∈ Ioo a b, HasDerivAt g (g' x) x) → ∀ s ∈ Ico 0 t,
      HasDerivAt (fun s => g (c + s)) (g' (c + s)) s := fun hg s hs => by
    exact (hg (c + s) (hp s hs)).comp_const_add c s
  have dm : ∀ {g g' : ℝ → ℝ}, (∀ x ∈ Ioo a b, HasDerivAt g (g' x) x) → ∀ s ∈ Ico 0 t,
      HasDerivAt (fun s => g (c - s)) (-g' (c - s)) s := fun hg s hs => by
    exact (hg (c - s) (hm s hs)).comp_const_sub c s
  set G : ℝ → ℝ := fun u => ∫ v in a..u, f v with hG
  have dG : ∀ x ∈ Ioo a b, HasDerivAt G (f x) x := fun x hx =>
    primitive_hasDerivAt cf hx (d₀ x hx).continuousAt
  have cG : ContinuousOn G (Icc a b) := by
    have := intervalIntegral.continuousOn_primitive_interval' (μ := volume) (a := a)
      (cf.intervalIntegrable_of_Icc hab) left_mem_uIcc
    rwa [uIcc_of_le hab] at this
  -- The error and its first three derivatives in the half-width.
  set E : ℝ → ℝ := fun s => G (c + s) - G (c - s) - s / 3 * (f (c - s) + 4 * f c + f (c + s))
  set E₁ : ℝ → ℝ := fun s => 2 / 3 * (f (c + s) + f (c - s)) - 4 / 3 * f c -
    s / 3 * (f₁ (c + s) - f₁ (c - s))
  set E₂ : ℝ → ℝ := fun s => 1 / 3 * (f₁ (c + s) - f₁ (c - s)) - s / 3 * (f₂ (c + s) + f₂ (c - s))
  set E₃ : ℝ → ℝ := fun s => -(s / 3 * (f₃ (c + s) - f₃ (c - s)))
  have dE : ∀ s ∈ Ico 0 t, HasDerivAt E (E₁ s) s := fun s hs => by
    have h := (((dp dG s hs).sub (dm dG s hs)).sub (((hasDerivAt_id s).div_const 3).mul
      (((dm d₀ s hs).add_const (4 * f c)).add (dp d₀ s hs))))
    refine (show HasDerivAt E _ s from h).congr_deriv ?_
    simp only [E₁, id, Pi.add_apply]
    ring
  have dE₁ : ∀ s ∈ Ico 0 t, HasDerivAt E₁ (E₂ s) s := fun s hs => by
    have h := ((((dp d₀ s hs).add (dm d₀ s hs)).const_mul (2 / 3)).sub_const (4 / 3 * f c)).sub
      (((hasDerivAt_id s).div_const 3).mul ((dp d₁ s hs).sub (dm d₁ s hs)))
    refine (show HasDerivAt E₁ _ s from h).congr_deriv ?_
    simp only [E₂, id, Pi.sub_apply]
    ring
  have dE₂ : ∀ s ∈ Ico 0 t, HasDerivAt E₂ (E₃ s) s := fun s hs => by
    have h := (((dp d₁ s hs).sub (dm d₁ s hs)).const_mul (1 / 3)).sub
      (((hasDerivAt_id s).div_const 3).mul ((dp d₂ s hs).add (dm d₂ s hs)))
    refine (show HasDerivAt E₂ _ s from h).congr_deriv ?_
    simp only [E₃, id, Pi.add_apply]
    ring
  have bE₃ : ∀ s ∈ Ico 0 t, |E₃ s| ≤ 2 / 3 * M * s ^ 2 := fun s hs => by
    have h := hL (c + s) (hp s hs) (c - s) (hm s hs)
    have hs0 : 0 ≤ s := hs.1
    have e : |c + s - (c - s)| = 2 * s := by
      rw [show c + s - (c - s) = 2 * s by ring, abs_of_nonneg (by linarith)]
    rw [e] at h
    simp only [E₃, abs_neg, abs_mul, abs_div, abs_of_nonneg hs0, abs_of_pos (by norm_num : (0:ℝ) < 3)]
    calc s / 3 * |f₃ (c + s) - f₃ (c - s)| ≤ s / 3 * (M * (2 * s)) :=
          mul_le_mul_of_nonneg_left h (by positivity)
      _ = 2 / 3 * M * s ^ 2 := by ring
  have cE₂ : ContinuousOn E₂ (Icc 0 t) :=
    (continuousOn_const.mul ((cp cf₁).sub (cm cf₁))).sub
      ((continuousOn_id.div_const 3).mul ((cp cf₂).add (cm cf₂)))
  have cE₁ : ContinuousOn E₁ (Icc 0 t) :=
    ((continuousOn_const.mul ((cp cf).add (cm cf))).sub continuousOn_const).sub
      ((continuousOn_id.div_const 3).mul ((cp cf₁).sub (cm cf₁)))
  have cE : ContinuousOn E (Icc 0 t) :=
    ((cp cG).sub (cm cG)).sub ((continuousOn_id.div_const 3).mul
      (((cm cf).add continuousOn_const).add (cp cf)))
  have bE₂ := fence (k := 2) cE₂ dE₂ (by simp [E₂]) bE₃
  have bE₁ := fence (k := 3) (K := 2 / 9 * M) cE₁ dE₁ (by simp only [E₁, add_zero, sub_zero]; ring)
    (fun s hs => (bE₂ s (Ico_subset_Icc_self hs)).trans_eq (by push_cast; ring))
  have bE := fence (k := 4) (K := 1 / 18 * M) cE dE (by simp [E])
    (fun s hs => (bE₁ s (Ico_subset_Icc_self hs)).trans_eq (by push_cast; ring))
  have hfin := bE t ⟨ht0.le, le_rfl⟩
  have e1 : c + t = b := by rw [hc, ht]; ring
  have e2 : c - t = a := by rw [hc, ht]; ring
  have hEt : E t = (∫ x in a..b, f x) - (b - a) / 6 * (f a + 4 * f ((a + b) / 2) + f b) := by
    simp only [E, hG, e1, e2, intervalIntegral.integral_same, sub_zero]
    rw [hc, ht]
    ring
  rw [hEt] at hfin
  refine hfin.trans_eq ?_
  rw [ht]
  push_cast
  ring

/-- `f` is continuous on `[a, b]` and four times differentiable inside it with `|f⁗| ≤ M` there.
The derivatives `f₁` and `f₂` are also continuous on the closed cell; given the other conditions,
the continuous extensions of `f'` and `f''` to the cell's ends meet this, since a bounded `f⁗` makes
`f''` and `f'` Lipschitz inside the cell. -/
def Smooth4 (f : ℝ → ℝ) (a b M : ℝ) : Prop :=
  ∃ f₁ f₂ f₃ f₄ : ℝ → ℝ, ContinuousOn f (Icc a b) ∧ ContinuousOn f₁ (Icc a b) ∧
    ContinuousOn f₂ (Icc a b) ∧ ∀ x ∈ Ioo a b, HasDerivAt f (f₁ x) x ∧ HasDerivAt f₁ (f₂ x) x ∧
      HasDerivAt f₂ (f₃ x) x ∧ HasDerivAt f₃ (f₄ x) x ∧ |f₄ x| ≤ M

/-- **Simpson's rule.**  For `f` with `Smooth4 f a b M` the rule
`(b - a)/6 (f(a) + 4 f((a + b)/2) + f(b))` is within `M (b - a)⁵ / 2880` of `∫ₐᵇ f`. -/
theorem simpson_remainder {f : ℝ → ℝ} {a b M : ℝ} (hab : a ≤ b) (hs : Smooth4 f a b M) :
    |(∫ x in a..b, f x) - (b - a) / 6 * (f a + 4 * f ((a + b) / 2) + f b)| ≤
      M * (b - a) ^ 5 / 2880 := by
  obtain ⟨f₁, f₂, f₃, f₄, cf, cf₁, cf₂, hd⟩ := hs
  refine simpson_lip hab cf cf₁ cf₂ (fun x hx => (hd x hx).1) (fun x hx => (hd x hx).2.1)
    (fun x hx => (hd x hx).2.2.1) fun x hx y hy => ?_
  have := (convex_Ioo a b).norm_image_sub_le_of_norm_hasDerivWithin_le (f := f₃) (f' := f₄)
    (fun z hz => (hd z hz).2.2.2.1.hasDerivWithinAt) (fun z hz => by
      simpa [Real.norm_eq_abs] using (hd z hz).2.2.2.2) hy hx
  simpa [Real.norm_eq_abs] using this

/-- The rule on the cell `[x, y]`. -/
noncomputable def rule (f : ℝ → ℝ) (x y : ℝ) : ℝ := (y - x) / 6 * (f x + 4 * f ((x + y) / 2) + f y)

/-- **The composite rule.**  For a nondecreasing sequence of `n + 1` points and `f` with
`Smooth4 f (x i) (x (i+1)) (M i)` on each cell of positive length, the sum of the cells' rules is
within `Σᵢ M i (x (i+1) - x i)⁵ / 2880` of `∫ f` over `[x 0, x n]`. -/
theorem simpson_mesh {f : ℝ → ℝ} {x M : ℕ → ℝ} {n : ℕ} (hx : ∀ i < n, x i ≤ x (i + 1))
    (hs : ∀ i < n, x i < x (i + 1) → Smooth4 f (x i) (x (i + 1)) (M i)) :
    |(∫ t in x 0..x n, f t) - ∑ i ∈ Finset.range n, rule f (x i) (x (i + 1))| ≤
      ∑ i ∈ Finset.range n, M i * (x (i + 1) - x i) ^ 5 / 2880 := by
  have hint : ∀ k < n, IntervalIntegrable f volume (x k) (x (k + 1)) := fun k hk => by
    rcases (hx k hk).eq_or_lt with he | hlt
    · rw [he]
    · obtain ⟨_, _, _, _, cf, -⟩ := hs k hk hlt
      exact cf.intervalIntegrable_of_Icc (hx k hk)
  rw [← intervalIntegral.sum_integral_adjacent_intervals hint, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i hi => ?_)
  have hi' := Finset.mem_range.mp hi
  rcases (hx i hi').eq_or_lt with he | hlt
  · simp [rule, he]
  · exact simpson_remainder (hx i hi') (hs i hi' hlt)

end Library.Numerics.Integration.Simpson
