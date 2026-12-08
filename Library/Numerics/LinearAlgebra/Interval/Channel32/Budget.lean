module

public import Library.Numerics.LinearAlgebra.Interval.Channel32.Arith

@[expose] public section

/-!
The error bounds of one output.  The sums `sl`, `su`, and `mg` of `K < 2^16` rounded products lie
within `err K S = γ_K S + K 2^-149` of the exact ends `L`, `U` and of the magnitude `S`, with
`γ_K = K / (2^24 - K)`, by `Library.Numerics.Reductions.Binary32.dot_bound`.  The widening
`E = ((mg + |b|) + 2^-125) q`, with `q` within one rounding of `(K + 4) 2^-23`, is at least
`err K S + 5 A 2^-24` after one more rounding, for `A = S + |b| + 2^-125` (`widen_bounds`), so
the ends `(sl + b) - E` and `(su + b) + E`, each operation rounded to nearest, lie at or beyond
`L + b` and `U + b` and within `(K + 4) A 2^-22` of them (`lower_end`, `upper_end`).
-/

namespace Library.Numerics.LinearAlgebra.Interval.Channel32

open CodeLib.IEEE32 (value Finite)

set_option exponentiation.threshold 4096

/-- The error bound of a left-to-right sum of `K` rounded binary32 products whose magnitudes sum
to `S`. -/
noncomputable def err (K : ℕ) (S : ℝ) : ℝ := (K : ℝ) / (2 ^ 24 - K) * S + K / 2 ^ 149

theorem err_le {K : ℕ} (hK : K < 2 ^ 16) {S β : ℝ} (hS : 0 ≤ S) (hβ : 0 ≤ β) :
    err K S ≤ 129 / 128 * (K / 2 ^ 24) * (S + β + 1 / 2 ^ 125) := by
  have hKr : (K : ℝ) < 2 ^ 16 := by exact_mod_cast hK
  have hK0 : (0 : ℝ) ≤ K := Nat.cast_nonneg K
  have hden : (0 : ℝ) < 2 ^ 24 - K := by linarith
  have hg : (K : ℝ) / (2 ^ 24 - K) ≤ 129 / 128 * (K / 2 ^ 24) := by
    rw [div_le_iff₀ hden]
    have : (K : ℝ) * (2 ^ 24 - (129 / 128) * (2 ^ 24 - K)) ≤ 0 := by
      apply mul_nonpos_of_nonneg_of_nonpos hK0
      nlinarith
    nlinarith
  unfold err
  have h1 : (K : ℝ) / (2 ^ 24 - K) * S ≤ 129 / 128 * (K / 2 ^ 24) * S :=
    mul_le_mul_of_nonneg_right hg hS
  have h2 : (K : ℝ) / 2 ^ 149 ≤ 129 / 128 * (K / 2 ^ 24) * (β + 1 / 2 ^ 125) := by
    have : (K : ℝ) / 2 ^ 149 = K / 2 ^ 24 * (1 / 2 ^ 125) := by ring
    rw [this]
    have hx : (0 : ℝ) ≤ K / 2 ^ 24 := by positivity
    nlinarith
  nlinarith

/-- The polynomial inequality from which the lower bound of the widening follows. -/
theorem budget_poly {x : ℝ} (hx0 : 0 ≤ x) (hx : x ≤ 1 / 2 ^ 8) :
    129 / 128 * x + 5 / 2 ^ 24 ≤
      ((1 - 129 / 128 * x - 5 / 2 ^ 24) * (2 * x + 8 / 2 ^ 24) * (1 - 1 / 2 ^ 24) ^ 2 -
        1 / 2 ^ 25) * (1 - 1 / 2 ^ 24) := by
  nlinarith [mul_nonneg hx0 (sub_nonneg.mpr hx), mul_nonneg hx0 hx0]

/-- The polynomial inequality from which the distance bound follows. -/
theorem dist_poly {x : ℝ} (hx0 : 0 ≤ x) (hx : x ≤ 1 / 2 ^ 8) :
    129 / 128 * x + 5 / 2 ^ 24 +
        ((1 + 129 / 128 * x + 5 / 2 ^ 24) * (2 * x + 8 / 2 ^ 24) * (1 + 1 / 2 ^ 24) ^ 2 +
          1 / 2 ^ 25) * (1 + 1 / 2 ^ 24) ≤
      4 * x + 16 / 2 ^ 24 := by
  nlinarith [mul_nonneg hx0 (sub_nonneg.mpr hx), mul_nonneg hx0 hx0]

/-! ### The widening over the reals -/

theorem sum_mg_bound {S β e vmg : ℝ} (hS : 0 ≤ S) (hβ : 0 ≤ β) (hmg : |vmg - S| ≤ e) :
    |vmg + β| ≤ (S + β + 1 / 2 ^ 125) + e := by
  have h1 := abs_sub_abs_le_abs_sub vmg S
  rw [abs_of_nonneg hS] at h1
  have h2 := abs_add_le vmg β
  rw [abs_of_nonneg hβ] at h2
  have : (0 : ℝ) < 1 / 2 ^ 125 := by positivity
  linarith

theorem m1_bound {A e y m1 : ℝ} (hA : 1 / 2 ^ 125 ≤ A) (he : e ≤ A / 128) (hy : |y| ≤ A + e)
    (h1 : |m1 - y| ≤ |y| / 2 ^ 24) : |m1 + 1 / 2 ^ 125| ≤ 3 * A := by
  have k1 : |y| / 2 ^ 24 ≤ (A + e) / 2 ^ 24 := div_le_div_of_nonneg_right hy (by positivity)
  have k2 := abs_sub_abs_le_abs_sub m1 y
  have k3 := abs_add_le m1 (1 / 2 ^ 125)
  rw [abs_of_pos (by positivity : (0 : ℝ) < 1 / 2 ^ 125)] at k3
  have hA0 : 0 ≤ A := le_trans (by positivity) hA
  have : (A + e) / 2 ^ 24 ≤ A := by
    rw [div_le_iff₀ (by positivity)]; nlinarith
  linarith

theorem m2_near {S β e vmg m1 m2 : ℝ} (hS : 0 ≤ S) (hβ : 0 ≤ β)
    (he : e ≤ (S + β + 1 / 2 ^ 125) / 128) (hmg : |vmg - S| ≤ e)
    (h1 : |m1 - (vmg + β)| ≤ |vmg + β| / 2 ^ 24)
    (h2 : |m2 - (m1 + 1 / 2 ^ 125)| ≤ |m1 + 1 / 2 ^ 125| / 2 ^ 24) :
    |m2 - (S + β + 1 / 2 ^ 125)| ≤ e + 5 * (S + β + 1 / 2 ^ 125) / 2 ^ 24 := by
  have hA : 1 / 2 ^ 125 ≤ S + β + 1 / 2 ^ 125 := by linarith
  have hy := sum_mg_bound hS hβ hmg
  have hm1 := m1_bound hA he hy h1
  have k1 : |vmg + β| / 2 ^ 24 ≤ 2 * (S + β + 1 / 2 ^ 125) / 2 ^ 24 :=
    div_le_div_of_nonneg_right (by linarith) (by positivity)
  have k2 : |m1 + 1 / 2 ^ 125| / 2 ^ 24 ≤ 3 * (S + β + 1 / 2 ^ 125) / 2 ^ 24 :=
    div_le_div_of_nonneg_right hm1 (by positivity)
  have k3 : m2 - (S + β + 1 / 2 ^ 125) =
      (m2 - (m1 + 1 / 2 ^ 125)) + (m1 - (vmg + β)) + (vmg - S) := by ring
  rw [k3]
  have t1 := abs_add_le ((m2 - (m1 + 1 / 2 ^ 125)) + (m1 - (vmg + β))) (vmg - S)
  have t2 := abs_add_le (m2 - (m1 + 1 / 2 ^ 125)) (m1 - (vmg + β))
  linarith

theorem prod_bounds {A x e m2 vq : ℝ} (hA : 1 / 2 ^ 125 ≤ A) (hAb : A ≤ 2 ^ 117) (hx0 : 0 ≤ x)
    (hx : x ≤ 1 / 2 ^ 8) (he : e ≤ 129 / 128 * x * A) (hm2 : |m2 - A| ≤ e + 5 * A / 2 ^ 24)
    (hq : |vq - (2 * x + 8 / 2 ^ 24)| ≤ (2 * x + 8 / 2 ^ 24) / 2 ^ 24) :
    A * (1 - 129 / 128 * x - 5 / 2 ^ 24) * ((2 * x + 8 / 2 ^ 24) * (1 - 1 / 2 ^ 24)) ≤ m2 * vq ∧
      m2 * vq ≤ A * (1 + 129 / 128 * x + 5 / 2 ^ 24) * ((2 * x + 8 / 2 ^ 24) * (1 + 1 / 2 ^ 24)) ∧
      0 ≤ m2 * vq ∧ m2 * vq ≤ 2 ^ 113 := by
  have hA0 : 0 < A := lt_of_lt_of_le (by positivity) hA
  have hm2lo : A * (1 - 129 / 128 * x - 5 / 2 ^ 24) ≤ m2 := by
    have := neg_abs_le (m2 - A); nlinarith
  have hm2hi : m2 ≤ A * (1 + 129 / 128 * x + 5 / 2 ^ 24) := by
    have := le_abs_self (m2 - A); nlinarith
  have hqlo : (2 * x + 8 / 2 ^ 24) * (1 - 1 / 2 ^ 24) ≤ vq := by
    have := neg_abs_le (vq - (2 * x + 8 / 2 ^ 24)); linarith
  have hqhi : vq ≤ (2 * x + 8 / 2 ^ 24) * (1 + 1 / 2 ^ 24) := by
    have := le_abs_self (vq - (2 * x + 8 / 2 ^ 24)); linarith
  have hc0 : 0 ≤ 1 - 129 / 128 * x - 5 / 2 ^ 24 := by linarith
  have hm2pos : 0 ≤ m2 := le_trans (mul_nonneg hA0.le hc0) hm2lo
  have hlo := mul_le_mul hm2lo hqlo (by positivity) hm2pos
  have hhi := mul_le_mul hm2hi hqhi (le_trans (by positivity) hqlo) (by positivity)
  refine ⟨hlo, hhi, le_trans (by positivity) hlo, hhi.trans ?_⟩
  have k1 : A * (1 + 129 / 128 * x + 5 / 2 ^ 24) ≤ 2 ^ 118 := by nlinarith
  have k2 : (2 * x + 8 / 2 ^ 24) * (1 + 1 / 2 ^ 24) ≤ 1 / 2 ^ 5 := by nlinarith
  calc A * (1 + 129 / 128 * x + 5 / 2 ^ 24) * ((2 * x + 8 / 2 ^ 24) * (1 + 1 / 2 ^ 24))
      ≤ 2 ^ 118 * (1 / 2 ^ 5) := mul_le_mul k1 k2 (by positivity) (by positivity)
    _ = 2 ^ 113 := by norm_num

theorem widen_real {A x e P vE : ℝ} (hA : 1 / 2 ^ 125 ≤ A) (hAb : A ≤ 2 ^ 117) (hx0 : 0 ≤ x)
    (hx : x ≤ 1 / 2 ^ 8) (he : e ≤ 129 / 128 * x * A)
    (hPlo : A * (1 - 129 / 128 * x - 5 / 2 ^ 24) * ((2 * x + 8 / 2 ^ 24) * (1 - 1 / 2 ^ 24)) ≤ P)
    (hPhi : P ≤ A * (1 + 129 / 128 * x + 5 / 2 ^ 24) * ((2 * x + 8 / 2 ^ 24) * (1 + 1 / 2 ^ 24)))
    (hP0 : 0 ≤ P) (h3 : |vE - P| ≤ P / 2 ^ 24 + 1 / 2 ^ 150) :
    0 ≤ vE ∧ vE ≤ 2 ^ 118 ∧ e + 5 * A / 2 ^ 24 ≤ vE * (1 - 1 / 2 ^ 24) ∧
      e + 5 * A / 2 ^ 24 + vE * (1 + 1 / 2 ^ 24) ≤ A * (4 * x + 16 / 2 ^ 24) := by
  have hA0 : 0 < A := lt_of_lt_of_le (by positivity) hA
  have h150 : (1 : ℝ) / 2 ^ 150 ≤ A / 2 ^ 25 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
  have hElo : P * (1 - 1 / 2 ^ 24) - A / 2 ^ 25 ≤ vE := by
    have := neg_abs_le (vE - P); linarith
  have hEhi : vE ≤ P * (1 + 1 / 2 ^ 24) + A / 2 ^ 25 := by
    have := le_abs_self (vE - P); linarith
  have hlow : A * (((1 - 129 / 128 * x - 5 / 2 ^ 24) * (2 * x + 8 / 2 ^ 24) *
      (1 - 1 / 2 ^ 24) ^ 2 - 1 / 2 ^ 25)) ≤ vE := by
    have := mul_le_mul_of_nonneg_right hPlo (by positivity : (0 : ℝ) ≤ 1 - 1 / 2 ^ 24)
    nlinarith
  have hhigh : vE ≤ A * (((1 + 129 / 128 * x + 5 / 2 ^ 24) * (2 * x + 8 / 2 ^ 24) *
      (1 + 1 / 2 ^ 24) ^ 2 + 1 / 2 ^ 25)) := by
    have := mul_le_mul_of_nonneg_right hPhi (by positivity : (0 : ℝ) ≤ 1 + 1 / 2 ^ 24)
    nlinarith
  have hb := budget_poly hx0 hx
  have hd := dist_poly hx0 hx
  have hpoly0 : 0 ≤ (1 - 129 / 128 * x - 5 / 2 ^ 24) * (2 * x + 8 / 2 ^ 24) *
      (1 - 1 / 2 ^ 24) ^ 2 - 1 / 2 ^ 25 := by nlinarith
  have hE0 : 0 ≤ vE := le_trans (mul_nonneg hA0.le hpoly0) hlow
  refine ⟨hE0, ?_, ?_, ?_⟩
  · refine hEhi.trans ?_
    have k1 : P ≤ 2 ^ 113 := by
      refine hPhi.trans ?_
      have k1 : A * (1 + 129 / 128 * x + 5 / 2 ^ 24) ≤ 2 ^ 118 := by nlinarith
      have k2 : (2 * x + 8 / 2 ^ 24) * (1 + 1 / 2 ^ 24) ≤ 1 / 2 ^ 5 := by nlinarith
      calc A * (1 + 129 / 128 * x + 5 / 2 ^ 24) * ((2 * x + 8 / 2 ^ 24) * (1 + 1 / 2 ^ 24))
          ≤ 2 ^ 118 * (1 / 2 ^ 5) := mul_le_mul k1 k2 (by positivity) (by positivity)
        _ = 2 ^ 113 := by norm_num
    nlinarith
  · have k := mul_le_mul_of_nonneg_left hb hA0.le
    have k2 := mul_le_mul_of_nonneg_right hlow (by positivity : (0 : ℝ) ≤ 1 - 1 / 2 ^ 24)
    nlinarith
  · have k := mul_le_mul_of_nonneg_left hd hA0.le
    have k2 := mul_le_mul_of_nonneg_right hhigh (by positivity : (0 : ℝ) ≤ 1 + 1 / 2 ^ 24)
    nlinarith

/-- **The widening.**  For `mg` within `err K S` of `S ≥ 0`, a small bias `b`, and `q` within one
rounding of `(K + 4) 2^-23`, the rounded `E = ((mg + |b|) + 2^-125) q` is finite, nonnegative,
at least `err K S + 5 A 2^-24` after one more rounding, and with that much and its own rounding
at most the distance bound, for `A = S + |b| + 2^-125`. -/
theorem widen_bounds {K : ℕ} (hK : K < 2 ^ 16) {S : ℝ} (hS0 : 0 ≤ S) (hS : S ≤ 2 ^ 116)
    {mg b q : Float32} (fmg : Finite mg.toBits) (hmg : |v32 mg - S| ≤ err K S) (hb : Small b)
    (fq : Finite q.toBits)
    (hq : |v32 q - ((K : ℝ) + 4) / 2 ^ 23| ≤ ((K : ℝ) + 4) / 2 ^ 23 / 2 ^ 24) :
    Finite ((mg + b.abs + tiny) * q).toBits ∧ 0 ≤ v32 ((mg + b.abs + tiny) * q) ∧
      v32 ((mg + b.abs + tiny) * q) ≤ 2 ^ 118 ∧
      err K S + 5 * (S + |v32 b| + 1 / 2 ^ 125) / 2 ^ 24 ≤
        v32 ((mg + b.abs + tiny) * q) * (1 - 1 / 2 ^ 24) ∧
      err K S + 5 * (S + |v32 b| + 1 / 2 ^ 125) / 2 ^ 24 +
        v32 ((mg + b.abs + tiny) * q) * (1 + 1 / 2 ^ 24) ≤ dist K S |v32 b| := by
  obtain ⟨fb, hbv⟩ := hb
  obtain ⟨fab, vab⟩ := abs_val fb
  obtain ⟨ft, vt⟩ := tiny_val
  have hβ0 : 0 ≤ |v32 b| := abs_nonneg _
  have hKr : (K : ℝ) < 2 ^ 16 := by exact_mod_cast hK
  have hx0 : (0 : ℝ) ≤ K / 2 ^ 24 := by positivity
  have hx : (K : ℝ) / 2 ^ 24 ≤ 1 / 2 ^ 8 := by
    have : (K : ℝ) / 2 ^ 24 ≤ 2 ^ 16 / 2 ^ 24 := div_le_div_of_nonneg_right hKr.le (by positivity)
    linarith [show (2 : ℝ) ^ 16 / 2 ^ 24 = 1 / 2 ^ 8 by norm_num]
  have heA := err_le hK hS0 hβ0
  have hA : 1 / 2 ^ 125 ≤ S + |v32 b| + 1 / 2 ^ 125 := by linarith
  have hAb : S + |v32 b| + 1 / 2 ^ 125 ≤ 2 ^ 117 := by
    have : (1 : ℝ) / 2 ^ 125 ≤ 1 := by norm_num
    linarith
  have he1 : err K S ≤ (S + |v32 b| + 1 / 2 ^ 125) / 128 := by
    have := mul_le_mul_of_nonneg_right hx (le_trans (by positivity) hA)
    nlinarith
  have hy := sum_mg_bound hS0 hβ0 hmg
  obtain ⟨f1, h1⟩ := add_rel fmg fab (by rw [vab]; linarith)
  rw [vab] at h1
  have hm1 := m1_bound hA he1 hy h1
  obtain ⟨f2, h2⟩ := add_rel f1 ft (by rw [vt]; linarith)
  rw [vt] at h2
  have hm2 := m2_near hS0 hβ0 he1 hmg h1 h2
  have hq' : |v32 q - (2 * ((K : ℝ) / 2 ^ 24) + 8 / 2 ^ 24)| ≤
      (2 * ((K : ℝ) / 2 ^ 24) + 8 / 2 ^ 24) / 2 ^ 24 := by
    have e : ((K : ℝ) + 4) / 2 ^ 23 = 2 * ((K : ℝ) / 2 ^ 24) + 8 / 2 ^ 24 := by ring
    rw [← e]; exact hq
  obtain ⟨hPlo, hPhi, hP0, hPb⟩ := prod_bounds hA hAb hx0 hx heA hm2 hq'
  obtain ⟨f3, h3⟩ := mul_rel f2 fq (by rw [abs_of_nonneg hP0]; linarith)
  rw [abs_of_nonneg hP0] at h3
  obtain ⟨r1, r2, r3, r4⟩ := widen_real hA hAb hx0 hx heA hPlo hPhi hP0 h3
  refine ⟨f3, r1, r2, r3, ?_⟩
  have hdist : dist K S |v32 b| =
      (S + |v32 b| + 1 / 2 ^ 125) * (4 * ((K : ℝ) / 2 ^ 24) + 16 / 2 ^ 24) := by
    unfold dist; ring
  rw [hdist]
  exact r4

/-- The sum of a rounded sum within `err K S` of `L`, `|L| ≤ S`, and a small bias. -/
theorem shifted_bound {K : ℕ} (hK : K < 2 ^ 16) {S L : ℝ} (hS0 : 0 ≤ S) (hS : S ≤ 2 ^ 116)
    (hL : |L| ≤ S) {sl b : Float32} (fsl : Finite sl.toBits) (hsl : |v32 sl - L| ≤ err K S)
    (hb : Small b) :
    Finite (sl + b).toBits ∧
      |v32 (sl + b) - (v32 sl + v32 b)| ≤ 2 * (S + |v32 b| + 1 / 2 ^ 125) / 2 ^ 24 ∧
      |v32 (sl + b)| ≤ 3 * (S + |v32 b| + 1 / 2 ^ 125) := by
  obtain ⟨fb, hbv⟩ := hb
  have hβ0 : 0 ≤ |v32 b| := abs_nonneg _
  have heA := err_le hK hS0 hβ0
  have hKr : (K : ℝ) < 2 ^ 16 := by exact_mod_cast hK
  have hx : (K : ℝ) / 2 ^ 24 ≤ 1 / 2 ^ 8 := by
    have : (K : ℝ) / 2 ^ 24 ≤ 2 ^ 16 / 2 ^ 24 := div_le_div_of_nonneg_right hKr.le (by positivity)
    linarith [show (2 : ℝ) ^ 16 / 2 ^ 24 = 1 / 2 ^ 8 by norm_num]
  have hA : 1 / 2 ^ 125 ≤ S + |v32 b| + 1 / 2 ^ 125 := by linarith
  have he1 : err K S ≤ (S + |v32 b| + 1 / 2 ^ 125) / 128 := by
    have := mul_le_mul_of_nonneg_right hx (le_trans (by positivity) hA)
    nlinarith
  have hsum : |v32 sl + v32 b| ≤ 2 * (S + |v32 b| + 1 / 2 ^ 125) := by
    have k1 := abs_sub_abs_le_abs_sub (v32 sl) L
    have k2 := abs_add_le (v32 sl) (v32 b)
    have : (0 : ℝ) < 1 / 2 ^ 125 := by positivity
    linarith
  obtain ⟨ft, ht⟩ := add_rel fsl fb (by linarith)
  have k : |v32 sl + v32 b| / 2 ^ 24 ≤ 2 * (S + |v32 b| + 1 / 2 ^ 125) / 2 ^ 24 :=
    div_le_div_of_nonneg_right hsum (by positivity)
  refine ⟨ft, ht.trans k, ?_⟩
  have k2 := abs_sub_abs_le_abs_sub (v32 (sl + b)) (v32 sl + v32 b)
  have hA0 : 0 ≤ S + |v32 b| + 1 / 2 ^ 125 := le_trans (by positivity) hA
  have : 2 * (S + |v32 b| + 1 / 2 ^ 125) / 2 ^ 24 ≤ S + |v32 b| + 1 / 2 ^ 125 := by
    rw [div_le_iff₀ (by positivity)]; nlinarith
  linarith

/-- **The lower end.**  For a rounded sum `sl` within `err K S` of `L` with `|L| ≤ S`, the rounded
`(sl + b) - E` is finite, at most `L + b`, and within `dist K S |b|` of it. -/
theorem lower_end {K : ℕ} (hK : K < 2 ^ 16) {S L : ℝ} (hS0 : 0 ≤ S) (hS : S ≤ 2 ^ 116)
    (hL : |L| ≤ S) {sl mg b q : Float32} (fsl : Finite sl.toBits) (hsl : |v32 sl - L| ≤ err K S)
    (fmg : Finite mg.toBits) (hmg : |v32 mg - S| ≤ err K S) (hb : Small b)
    (fq : Finite q.toBits)
    (hq : |v32 q - ((K : ℝ) + 4) / 2 ^ 23| ≤ ((K : ℝ) + 4) / 2 ^ 23 / 2 ^ 24) :
    Finite ((sl + b) - (mg + b.abs + tiny) * q).toBits ∧
      v32 ((sl + b) - (mg + b.abs + tiny) * q) ≤ L + v32 b ∧
      L + v32 b - v32 ((sl + b) - (mg + b.abs + tiny) * q) ≤ dist K S |v32 b| := by
  obtain ⟨fE, hE0, hEb, hlow, hd⟩ := widen_bounds hK hS0 hS fmg hmg hb fq hq
  obtain ⟨ft, ht, htb⟩ := shifted_bound hK hS0 hS hL fsl hsl hb
  generalize (mg + b.abs + tiny) * q = E at fE hE0 hEb hlow hd ⊢
  generalize sl + b = t at ft ht htb ⊢
  have hA : S + |v32 b| + 1 / 2 ^ 125 ≤ 2 ^ 117 := by
    have := hb.2; have : (1 : ℝ) / 2 ^ 125 ≤ 1 := by norm_num
    linarith
  have hdiff : |v32 t - v32 E| ≤ |v32 t| + v32 E := by
    have := abs_sub (v32 t) (v32 E); rw [abs_of_nonneg hE0] at this; exact this
  obtain ⟨fl, hl⟩ := sub_rel ft fE (by linarith)
  have hl' : |v32 (t - E) - (v32 t - v32 E)| ≤ (|v32 t| + v32 E) / 2 ^ 24 :=
    hl.trans (div_le_div_of_nonneg_right hdiff (by positivity))
  have k1 := le_abs_self (v32 (t - E) - (v32 t - v32 E))
  have k2 := neg_abs_le (v32 (t - E) - (v32 t - v32 E))
  have k3 := le_abs_self (v32 t - (v32 sl + v32 b))
  have k4 := neg_abs_le (v32 t - (v32 sl + v32 b))
  have k5 := le_abs_self (v32 sl - L)
  have k6 := neg_abs_le (v32 sl - L)
  refine ⟨fl, ?_, ?_⟩
  · nlinarith
  · nlinarith

/-- **The upper end.**  For a rounded sum `su` within `err K S` of `U` with `|U| ≤ S`, the rounded
`(su + b) + E` is finite, at least `U + b`, and within `dist K S |b|` of it. -/
theorem upper_end {K : ℕ} (hK : K < 2 ^ 16) {S U : ℝ} (hS0 : 0 ≤ S) (hS : S ≤ 2 ^ 116)
    (hU : |U| ≤ S) {su mg b q : Float32} (fsu : Finite su.toBits) (hsu : |v32 su - U| ≤ err K S)
    (fmg : Finite mg.toBits) (hmg : |v32 mg - S| ≤ err K S) (hb : Small b)
    (fq : Finite q.toBits)
    (hq : |v32 q - ((K : ℝ) + 4) / 2 ^ 23| ≤ ((K : ℝ) + 4) / 2 ^ 23 / 2 ^ 24) :
    Finite ((su + b) + (mg + b.abs + tiny) * q).toBits ∧
      U + v32 b ≤ v32 ((su + b) + (mg + b.abs + tiny) * q) ∧
      v32 ((su + b) + (mg + b.abs + tiny) * q) - (U + v32 b) ≤ dist K S |v32 b| := by
  obtain ⟨fE, hE0, hEb, hlow, hd⟩ := widen_bounds hK hS0 hS fmg hmg hb fq hq
  obtain ⟨ft, ht, htb⟩ := shifted_bound hK hS0 hS hU fsu hsu hb
  generalize (mg + b.abs + tiny) * q = E at fE hE0 hEb hlow hd ⊢
  generalize su + b = t at ft ht htb ⊢
  have hA : S + |v32 b| + 1 / 2 ^ 125 ≤ 2 ^ 117 := by
    have := hb.2; have : (1 : ℝ) / 2 ^ 125 ≤ 1 := by norm_num
    linarith
  have hsum : |v32 t + v32 E| ≤ |v32 t| + v32 E := by
    have := abs_add_le (v32 t) (v32 E); rw [abs_of_nonneg hE0] at this; exact this
  obtain ⟨fu, hu⟩ := add_rel ft fE (by linarith)
  have hu' : |v32 (t + E) - (v32 t + v32 E)| ≤ (|v32 t| + v32 E) / 2 ^ 24 :=
    hu.trans (div_le_div_of_nonneg_right hsum (by positivity))
  have k1 := le_abs_self (v32 (t + E) - (v32 t + v32 E))
  have k2 := neg_abs_le (v32 (t + E) - (v32 t + v32 E))
  have k3 := le_abs_self (v32 t - (v32 su + v32 b))
  have k4 := neg_abs_le (v32 t - (v32 su + v32 b))
  have k5 := le_abs_self (v32 su - U)
  have k6 := neg_abs_le (v32 su - U)
  refine ⟨fu, ?_, ?_⟩
  · nlinarith
  · nlinarith

end Library.Numerics.LinearAlgebra.Interval.Channel32
