module

public import Library.Numerics.Interval.Cells.Spec
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Analysis.Calculus.Deriv.Polynomial
public import Mathlib.Analysis.Real.Pi.Bounds

@[expose] public section

/-!
The real analysis of the cell certificate.  `fits_encloses` is the symmetric rule;
`fits_of_hasDerivAt` derives the certificate relation from a derivative bound by the mean value
theorem, and `fits_polynomial` and `fits_sin` apply it to polynomials and sinusoids.  `cover` states
that the closed cells cover `[x_0, x_n]`.  `fits_sep` bounds the difference of two functions that
meet one certificate, and `aliasing` applies it to the perturbation `bump`, which vanishes at every
node.
-/

namespace Library.Numerics.Interval.Cells

open CodeLib.IEEE64 (value Finite)

/-- The symmetric rule: a function that meets the certificate lies between
`lo_i - M_i (t - x_i)` and `hi_i + M_i (t - x_i)` on cell `i`. -/
theorem fits_encloses {x lo hi m : Array Float} {f : ℝ → ℝ} (hf : Fits x lo hi m f) {i : ℕ}
    (hin : i < lo.size) {t : ℝ} (h1 : val x i ≤ t) (h2 : t ≤ val x (i + 1)) :
    val lo i - val m i * (t - val x i) ≤ f t ∧ f t ≤ val hi i + val m i * (t - val x i) := by
  obtain ⟨hl, hh, hd⟩ := hf i hin
  obtain ⟨d1, d2⟩ := abs_le.mp (hd t h1 h2)
  constructor <;> linarith

/-- The derivative premise: continuity on each closed cell and a derivative of magnitude at most
`M_i` inside it, with the node values in the value intervals, give the certificate relation. -/
theorem fits_of_hasDerivAt {x lo hi m : Array Float} {f f' : ℝ → ℝ}
    (hv : ∀ i < lo.size, val lo i ≤ f (val x i) ∧ f (val x i) ≤ val hi i)
    (hc : ∀ i < lo.size, ContinuousOn f (Set.Icc (val x i) (val x (i + 1))))
    (hd : ∀ i < lo.size, ∀ t, val x i < t → t < val x (i + 1) →
      HasDerivAt f (f' t) t ∧ |f' t| ≤ val m i) :
    Fits x lo hi m f := by
  intro i hin
  refine ⟨(hv i hin).1, (hv i hin).2, fun t h1 h2 => ?_⟩
  rcases h1.lt_or_eq with h1 | h1
  · obtain ⟨c, hc', he⟩ := exists_hasDerivAt_eq_slope f f' h1
      ((hc i hin).mono (Set.Icc_subset_Icc le_rfl h2))
      fun c hc' => (hd i hin c hc'.1 (lt_of_lt_of_le hc'.2 h2)).1
    have hb := (hd i hin c hc'.1 (lt_of_lt_of_le hc'.2 h2)).2
    have hpos : 0 < t - val x i := sub_pos.mpr h1
    rw [he, abs_div, abs_of_pos hpos, div_le_iff₀ hpos] at hb
    exact hb
  · subst h1
    simp

/-- A Lipschitz premise: a function `K_i`-Lipschitz on each closed cell with `K_i ≤ M_i`, with the
node values in the value intervals, meets the certificate.  It covers functions with kinks, such as
`|t - c|` and the output of a ReLU, which have no derivative at some points. -/
theorem fits_of_lipschitzOnWith {x lo hi m : Array Float} {f : ℝ → ℝ} {K : ℕ → NNReal}
    (hv : ∀ i < lo.size, val lo i ≤ f (val x i) ∧ f (val x i) ≤ val hi i)
    (hl : ∀ i < lo.size, LipschitzOnWith (K i) f (Set.Icc (val x i) (val x (i + 1))))
    (hK : ∀ i < lo.size, (K i : ℝ) ≤ val m i) :
    Fits x lo hi m f := by
  intro i hin
  refine ⟨(hv i hin).1, (hv i hin).2, fun t h1 h2 => ?_⟩
  have hd := (hl i hin).dist_le_mul t ⟨h1, h2⟩ (val x i) ⟨le_rfl, h1.trans h2⟩
  rw [Real.dist_eq, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr h1)] at hd
  exact hd.trans (mul_le_mul_of_nonneg_right (hK i hin) (sub_nonneg.mpr h1))

/-- A polynomial meets the certificate when its node values lie in the value intervals and the
slope bounds bound its derivative on each closed cell. -/
theorem fits_polynomial {x lo hi m : Array Float} (p : Polynomial ℝ)
    (hv : ∀ i < lo.size, val lo i ≤ p.eval (val x i) ∧ p.eval (val x i) ≤ val hi i)
    (hd : ∀ i < lo.size, ∀ t, val x i ≤ t → t ≤ val x (i + 1) →
      |p.derivative.eval t| ≤ val m i) :
    Fits x lo hi m p.eval :=
  fits_of_hasDerivAt (f' := fun t => p.derivative.eval t) hv
    (fun _ _ => p.continuous.continuousOn)
    fun i hin t h1 h2 => ⟨p.hasDerivAt t, hd i hin t h1.le h2.le⟩

/-- A sinusoid `A sin(ω t + φ)` meets the certificate when its node values lie in the value
intervals and every slope bound is at least `|A ω|`. -/
theorem fits_sin {x lo hi m : Array Float} (A ω φ : ℝ)
    (hv : ∀ i < lo.size, val lo i ≤ A * Real.sin (ω * val x i + φ) ∧
      A * Real.sin (ω * val x i + φ) ≤ val hi i)
    (hm : ∀ i < lo.size, |A * ω| ≤ val m i) :
    Fits x lo hi m fun t => A * Real.sin (ω * t + φ) := by
  refine fits_of_hasDerivAt (f' := fun t => A * (Real.cos (ω * t + φ) * ω)) hv
    (fun _ _ => (continuous_const.mul
      (Real.continuous_sin.comp ((continuous_const.mul continuous_id).add continuous_const))).continuousOn)
    fun i hin t _ _ => ⟨?_, ?_⟩
  · have hl : HasDerivAt (fun t => ω * t + φ) ω t := by
      simpa using ((hasDerivAt_id t).const_mul ω).add_const φ
    exact (hl.sin).const_mul A
  · calc |A * (Real.cos (ω * t + φ) * ω)| = |A * ω| * |Real.cos (ω * t + φ)| := by
          simp only [abs_mul]; ring
      _ ≤ |A * ω| * 1 := mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (abs_nonneg _)
      _ ≤ val m i := by rw [mul_one]; exact hm i hin

/-- The closed cells of nondecreasing nodes cover `[x_0, x_n]`, the right end included. -/
theorem cover {x : Array Float} {n : ℕ} (hn : 0 < n) (hx : ∀ i < n, val x i ≤ val x (i + 1))
    {t : ℝ} (h0 : val x 0 ≤ t) (h1 : t ≤ val x n) :
    ∃ i < n, val x i ≤ t ∧ t ≤ val x (i + 1) := by
  induction n with
  | zero => exact absurd hn (lt_irrefl 0)
  | succ n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hpos
    · exact ⟨0, Nat.zero_lt_one, h0, h1⟩
    · by_cases ht : t ≤ val x n
      · obtain ⟨i, hi, h⟩ := ih hpos (fun i hi => hx i (Nat.lt_succ_of_lt hi)) ht
        exact ⟨i, Nat.lt_succ_of_lt hi, h⟩
      · exact ⟨n, Nat.lt_succ_self n, (not_le.mp ht).le, h1⟩

/-- Two functions that meet one certificate differ on cell `i` by at most the width of its value
interval plus `2 M_i (t - x_i)`. -/
theorem fits_sep {x lo hi m : Array Float} {f g : ℝ → ℝ} (hf : Fits x lo hi m f)
    (hg : Fits x lo hi m g) {i : ℕ} (hin : i < lo.size) {t : ℝ} (h1 : val x i ≤ t)
    (h2 : t ≤ val x (i + 1)) :
    |g t - f t| ≤ val hi i - val lo i + 2 * val m i * (t - val x i) := by
  obtain ⟨f1, f2⟩ := fits_encloses hf hin h1 h2
  obtain ⟨g1, g2⟩ := fits_encloses hg hin h1 h2
  rw [abs_le]
  constructor <;> linarith

/-- The perturbation `(ε/2) (1 - cos(2πN t))` of the aliasing example (Hsiang, George, and
Anandkumar, arXiv:2611.09038v1, Section 1). -/
noncomputable def bump (N : ℕ) (ε t : ℝ) : ℝ := ε / 2 * (1 - Real.cos (2 * Real.pi * N * t))

/-- The perturbation vanishes at every node `j / N`, equals `ε` at the midpoints, and has a
derivative of magnitude at most `π N |ε|`. -/
theorem bump_facts (N : ℕ) (hN : 0 < N) (ε : ℝ) :
    (∀ j : ℤ, bump N ε (j / N) = 0) ∧ (∀ j : ℤ, bump N ε ((2 * j + 1) / (2 * N)) = ε) ∧
      ∀ t, HasDerivAt (bump N ε) (ε * Real.pi * N * Real.sin (2 * Real.pi * N * t)) t ∧
        |ε * Real.pi * N * Real.sin (2 * Real.pi * N * t)| ≤ Real.pi * N * |ε| := by
  have hN' : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  refine ⟨fun j => ?_, fun j => ?_, fun t => ⟨?_, ?_⟩⟩
  · have : 2 * Real.pi * N * (j / N) = (j : ℝ) * (2 * Real.pi) := by field_simp
    simp only [bump, this, Real.cos_int_mul_two_pi, sub_self, mul_zero]
  · have : 2 * Real.pi * N * ((2 * j + 1) / (2 * N)) = Real.pi + (j : ℝ) * (2 * Real.pi) := by
      field_simp; ring
    simp only [bump, this, Real.cos_add_int_mul_two_pi, Real.cos_pi]
    ring
  · have hl : HasDerivAt (fun t => 2 * Real.pi * N * t) (2 * Real.pi * N) t := by
      simpa using (hasDerivAt_id t).const_mul (2 * Real.pi * N)
    have := ((hl.cos).const_sub 1).const_mul (ε / 2)
    show HasDerivAt (fun y => ε / 2 * (1 - Real.cos (2 * Real.pi * N * y))) _ t
    convert this using 1
    ring
  · have hp : 0 ≤ Real.pi * N := by positivity
    calc |ε * Real.pi * N * Real.sin (2 * Real.pi * N * t)|
        = Real.pi * N * |ε| * |Real.sin (2 * Real.pi * N * t)| := by
          rw [abs_mul, abs_mul, abs_mul, abs_of_pos Real.pi_pos, Nat.abs_cast]; ring
      _ ≤ Real.pi * N * |ε| * 1 :=
          mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _) (mul_nonneg hp (abs_nonneg ε))
      _ = Real.pi * N * |ε| := mul_one _

/-- Node values alone certify nothing between the nodes: when `f` and `f + bump N ε` meet one
certificate on a cell `[j/N, (j+1)/N]`, the cell's value interval and slope bound satisfy
`|ε| ≤ hi_i - lo_i + M_i / N`. -/
theorem aliasing {x lo hi m : Array Float} {f : ℝ → ℝ} {N : ℕ} (hN : 0 < N) {ε : ℝ}
    (hf : Fits x lo hi m f) (hg : Fits x lo hi m fun t => f t + bump N ε t) {i : ℕ}
    (hin : i < lo.size) {j : ℤ} (hx0 : val x i = j / N) (hx1 : val x (i + 1) = (j + 1) / N) :
    |ε| ≤ val hi i - val lo i + val m i / N := by
  have hNr : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have ht0 : val x i ≤ (2 * j + 1) / (2 * N) := by
    rw [hx0, div_le_div_iff₀ hNr (by positivity)]; nlinarith
  have ht1 : (2 * j + 1) / (2 * N) ≤ val x (i + 1) := by
    rw [hx1, div_le_div_iff₀ (by positivity) hNr]; nlinarith
  have hs := fits_sep hf hg hin ht0 ht1
  rw [(bump_facts N hN ε).2.1 j, add_sub_cancel_left] at hs
  have hd : (2 * j + 1) / (2 * N) - val x i = 1 / (2 * N) := by
    rw [hx0]; field_simp; ring
  rw [hd] at hs
  calc |ε| ≤ val hi i - val lo i + 2 * val m i * (1 / (2 * N)) := hs
    _ = val hi i - val lo i + val m i / N := by field_simp

/-- The aliasing example (Hsiang, George, and Anandkumar, arXiv:2611.09038v1, Section 1), with
`N = 8` and `ε = 0.2`: the perturbation vanishes at every node `j/8`, and on the single cell
`[0, 1/8]` with the value interval `[0, 0]` at its left node and a slope bound `2π ≤ M_0 ≤ 9`,
`sin(2π t)` meets the certificate and `sin(2π t) + bump 8 0.2 t` does not. -/
theorem aliasing_sin_bump {x lo hi m : Array Float} (hn : lo.size = 1) (hx0 : val x 0 = 0)
    (hx1 : val x 1 = 1 / 8) (hl : val lo 0 = 0) (hh : val hi 0 = 0)
    (hm1 : 2 * Real.pi ≤ val m 0) (hm : val m 0 ≤ 9) :
    (∀ j : ℤ, bump 8 (1 / 5) (j / 8) = 0) ∧ Fits x lo hi m (fun t => Real.sin (2 * Real.pi * t)) ∧
      ¬Fits x lo hi m fun t => Real.sin (2 * Real.pi * t) + bump 8 (1 / 5) t := by
  refine ⟨fun j => by simpa using (bump_facts 8 (by norm_num) (1 / 5)).1 j, ?_, ?_⟩
  · have e : (fun t => Real.sin (2 * Real.pi * t)) = fun t => 1 * Real.sin (2 * Real.pi * t + 0) := by
      funext t; simp
    rw [e]
    refine fits_sin 1 (2 * Real.pi) 0 (fun i hi => ?_) (fun i hi => ?_)
    · obtain rfl : i = 0 := by omega
      rw [hx0, hl, hh]; simp
    · obtain rfl : i = 0 := by omega
      rw [one_mul, abs_of_pos (by positivity)]; exact hm1
  have hn : 0 < lo.size := by omega
  intro hf
  obtain ⟨-, -, hd⟩ := hf 0 hn
  have ht0 : val x 0 ≤ 1 / 16 := by rw [hx0]; norm_num
  have ht1 : (1 : ℝ) / 16 ≤ val x (0 + 1) := by rw [zero_add, hx1]; norm_num
  have h := hd (1 / 16) ht0 ht1
  have hb := (bump_facts 8 (by norm_num) (1 / 5)).2.1 0
  have hb0 := (bump_facts 8 (by norm_num) (1 / 5)).1 0
  simp only [Int.cast_zero, mul_zero, zero_add, zero_div] at hb hb0
  rw [hx0] at h
  norm_num at hb
  simp only [mul_zero, Real.sin_zero, zero_add, sub_zero, hb, hb0] at h
  have e2 : 2 * Real.pi * (1 / 16) = Real.pi / 8 := by ring
  rw [e2] at h
  have hp1 := Real.pi_gt_d2
  have hp2 := Real.pi_lt_d2
  have hs := Real.sin_gt_sub_cube (x := Real.pi / 8) (by positivity)
  have hc : (Real.pi / 8) ^ 3 / 6 < 1 / 50 := by
    have : Real.pi / 8 < 0.4 := by linarith
    have h0 : 0 < Real.pi / 8 := by positivity
    have : (Real.pi / 8) ^ 3 < 0.4 ^ 3 := by gcongr
    linarith
  have hpos : 0 < Real.sin (Real.pi / 8) + 1 / 5 := by linarith
  rw [abs_of_pos hpos] at h
  have : val m 0 * (1 / 16) ≤ 9 / 16 := by linarith
  linarith

end Library.Numerics.Interval.Cells
