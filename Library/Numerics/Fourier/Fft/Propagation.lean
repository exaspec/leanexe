module

public import Library.Numerics.Fourier.Fft.Error
public import Library.Numerics.Fourier.Fft.Factor

@[expose] public section

namespace Library.Numerics.Fourier.Fft

open CodeLib.IEEE64 (value Finite)
open LeanExe.ProofKit.F64Approx LeanExe.Dialect Finset

set_option exponentiation.threshold 4096

/-- Perturbing the inputs to a unit-modulus transform adds at most the sum
of the input errors to the error at each output. -/
theorem Exact.transform_diff {w : ℂ} (hw : ‖w‖ = 1) (n : ℕ) (x y : ℕ → ℂ) (k : ℕ) :
    ‖dftRing w n x k - dftRing w n y k‖ ≤ ∑ j ∈ range n, ‖x j - y j‖ := by
  rw [dftRing, dftRing, ← sum_sub_distrib]
  apply (norm_sum_le _ _).trans
  exact sum_le_sum fun j _ => by rw [← sub_mul, norm_mul, norm_pow, hw, one_pow, mul_one]

theorem Exact.fft_diff (m : ℕ) (x y : ℕ → ℂ) (k : ℕ) (hk : k < 2 ^ m) :
    ‖fft m x k - fft m y k‖ ≤ ∑ j ∈ range (2 ^ m), ‖x j - y j‖ := by
  rw [fft_eq_dft _ _ _ hk, fft_eq_dft _ _ _ hk, dft_eq_dftRing, dft_eq_dftRing]
  exact transform_diff (norm_twiddle _ _) _ _ _ _

noncomputable def radius (xs : Array Float) (m : ℕ) : ℝ :=
  m * (36 / 2 ^ 53) * (∑ j ∈ range (2 ^ m), ‖sig xs j‖) + 2 ^ m / 2 ^ 1072

theorem radius_le {m : ℕ} {xs : Array Float} (hm : m ≤ 28)
    (hM : (∑ j ∈ range (2 ^ m), ‖sig xs j‖) ≤ 2 ^ 1000) : radius xs m ≤ 2 ^ 960 := by
  have h : (m : ℝ) ≤ 28 := by exact_mod_cast hm
  have p : (2 : ℝ) ^ m ≤ 2 ^ 28 := pow_le_pow_right₀ (by norm_num) hm
  unfold radius
  refine le_trans (b := (28 : ℝ) * (36 / 2 ^ 53) * (2 ^ 1000) + 2 ^ 28 / 2 ^ 1072) ?_ (by norm_num)
  exact add_le_add (mul_le_mul (mul_le_mul_of_nonneg_right h (by positivity))
    hM (by positivity) (by positivity)) (div_le_div_of_nonneg_right p (by positivity))

structure ApproxAt (xs : Array Float) (k : ℕ) (x : ℂ) (E : ℝ) : Prop where
  re : Finite xs[2 * k]!.toBits
  im : Finite xs[2 * k + 1]!.toBits
  error : ‖sig xs k - x‖ ≤ E

theorem ApproxAt.transfer {xs : Array Float} {k : ℕ} {x y : ℂ} {E D : ℝ}
    (h : ApproxAt xs k x E) (err : ‖x - y‖ ≤ D) : ApproxAt xs k y (E + D) :=
  ⟨h.re, h.im, (norm_sub_le_norm_sub_add_norm_sub _ x _).trans (add_le_add h.error err)⟩

theorem ApproxAt.coordinates {xs : Array Float} {k : ℕ} {x : ℂ} {E : ℝ}
    (h : ApproxAt xs k x E) :
    FApprox xs[2 * k]! x.re E ∧ FApprox xs[2 * k + 1]! x.im E :=
  ⟨⟨h.re, (Complex.abs_re_le_norm _).trans h.error⟩,
    ⟨h.im, (Complex.abs_im_le_norm _).trans h.error⟩⟩

theorem core_radius (xs : Array Float) (m : ℕ) (hm : m ≤ 28) (hf : ∀ v ∈ xs, Finite v.toBits)
    (hM : mass (sig xs) m m 0 ≤ 2 ^ 1000) (k : ℕ) (hk : k < 2 ^ m) :
    ApproxAt (core xs m) k (Exact.fft m (sig xs) k) (radius xs m) := by
  obtain ⟨f0, f1, herr⟩ := stage_error xs m hm hf hM m le_rfl 0 (by simp) k hk
  simp only [zero_mul, zero_add] at f0 f1 herr
  refine ⟨f0, f1, herr.trans ?_⟩
  rw [radius, ← mass_total]
  exact final_bound_tight m hm _ _ (mass_nonneg _ _ _ _) le_rfl

theorem fft_radius (xs : Array Float) (m : ℕ) (hsz : xs.size = 2 * 2 ^ m) (hm : m ≤ 28)
    (ok : massOk xs 0 xs.size.toUInt64 = true) :
    ∀ k < 2 ^ m, ApproxAt (fft xs) k (Exact.fft m (sig xs) k) (radius xs m) := by
  have hp : 2 ^ m ≤ 2 ^ 28 := Nat.pow_le_pow_right (by decide) hm
  have hok : massOk xs (UInt64.ofNat 0) (UInt64.ofNat xs.size) = true := by
    simpa [size_toUInt64 xs (by omega)] using ok
  obtain ⟨hfin, hmass⟩ := massOk_sound xs 0 xs.size (by omega) (by omega) hok
  rw [hsz, mass_pairs] at hmass
  rw [fft_eq_bufs _ _ hsz (by omega) ok]
  exact core_radius xs m hm (forall_mem_of_get xs hfin) ((mass_total_le _ _).trans (by
    simpa using hmass))

theorem fft_propagate (xs : Array Float) (m : ℕ) (hsz : xs.size = 2 * 2 ^ m) (hm : m ≤ 28)
    (ok : massOk xs 0 xs.size.toUInt64 = true)
    (x : ℕ → ℂ) (E : ℕ → ℝ) (herr : ∀ j < 2 ^ m, ‖sig xs j - x j‖ ≤ E j)
    (k : ℕ) (hk : k < 2 ^ m) :
    ApproxAt (fft xs) k (Exact.fft m x k) (radius xs m + ∑ j ∈ range (2 ^ m), E j) :=
  (fft_radius xs m hsz hm ok k hk).transfer ((Exact.fft_diff m _ x k hk).trans
    (sum_le_sum fun j hj => herr j (mem_range.mp hj)))

theorem ApproxAt.mono {xs : Array Float} {k : ℕ} {x : ℂ} {E D : ℝ}
    (h : ApproxAt xs k x E) (le : E ≤ D) : ApproxAt xs k x D :=
  ⟨h.re, h.im, h.error.trans le⟩

theorem ApproxAt.norm_le {xs : Array Float} {k : ℕ} {x : ℂ} {E : ℝ}
    (h : ApproxAt xs k x E) : ‖sig xs k‖ ≤ ‖x‖ + E :=
  (norm_le_norm_add_norm_sub x _).trans (add_le_add_right (by rw [norm_sub_rev]; exact h.error) _)

theorem Exact.fft_norm (m : ℕ) (x : ℕ → ℂ) (k : ℕ) (hk : k < 2 ^ m) :
    ‖fft m x k‖ ≤ ∑ j ∈ range (2 ^ m), ‖x j‖ := by
  have h := stages_norm_le x m m le_rfl 0 (by simp) k hk
  rw [mass_total, zero_mul, zero_add] at h
  exact h

noncomputable def rectangleRadius (a b : ℕ) (rows : ℕ → Array Float) : ℝ :=
  let M := ∑ i ∈ range (2 ^ a), ∑ j ∈ range (2 ^ b), ‖sig (rows i) j‖
  let D := b * (36 / 2 ^ 53) * M + 2 ^ (a + b) / 2 ^ 1072
  a * (36 / 2 ^ 53) * (M + D) + 2 ^ a / 2 ^ 1072 + D

theorem rectangle_radius_le (a b : ℕ) (rows : ℕ → Array Float) (col : Array Float)
    (bound : ∀ i < 2 ^ a, ‖sig col i‖ ≤
      (∑ j ∈ range (2 ^ b), ‖sig (rows i) j‖) + radius (rows i) b) :
    radius col a + ∑ i ∈ range (2 ^ a), radius (rows i) b ≤ rectangleRadius a b rows := by
  let M := ∑ i ∈ range (2 ^ a), ∑ j ∈ range (2 ^ b), ‖sig (rows i) j‖
  let D := b * (36 / 2 ^ 53) * M + 2 ^ (a + b) / 2 ^ 1072
  have hD : ∑ i ∈ range (2 ^ a), radius (rows i) b = D := by
    simp only [radius, sum_add_distrib, ← mul_sum, sum_const, card_range, nsmul_eq_mul, D, M]
    push_cast
    rw [pow_add, mul_div_assoc]
  have hM : ∑ i ∈ range (2 ^ a), ‖sig col i‖ ≤ M + D := by
    rw [← hD]
    unfold M
    rw [← sum_add_distrib]
    exact sum_le_sum fun i hi => bound i (mem_range.mp hi)
  rw [hD]
  exact add_le_add_left (add_le_add_left (mul_le_mul_of_nonneg_left hM (by positivity)) _) _

section

variable (a b : ℕ) (ha : a ≤ 28) (hb : b ≤ 28)
    (rows : ℕ → Array Float) (col : Array Float)
    (rowSize : ∀ i < 2 ^ a, (rows i).size = 2 * 2 ^ b)
    (rowOk : ∀ i < 2 ^ a, massOk (rows i) 0 (rows i).size.toUInt64 = true)
    (colSize : col.size = 2 * 2 ^ a) (colOk : massOk col 0 col.size.toUInt64 = true)
    (p q : ℕ) (hp : p < 2 ^ a) (hq : q < 2 ^ b)
    (layout : ∀ i < 2 ^ a, sig col i = sig (fft (rows i)) q)

include ha hb rowSize rowOk colSize colOk hp hq layout

/-- A row pass followed by a column pass.  Each row contributes its error once.
The column's error depends on the binary64 values passed to that transform. -/
theorem fft2_radius :
    ApproxAt (fft col) p (Exact.fft2 a b (fun i => sig (rows i)) p q)
      (radius col a + ∑ i ∈ range (2 ^ a), radius (rows i) b) := by
  refine fft_propagate col a colSize ha colOk (fun i => Exact.fft b (sig (rows i)) q)
    (fun i => radius (rows i) b) ?_ p hp
  intro i hi
  rw [layout i hi]
  exact (fft_radius (rows i) b (rowSize i hi) hb (rowOk i hi) q hq).error

theorem fft2_input_error :
    ApproxAt (fft col) p (Exact.fft2 a b (fun i => sig (rows i)) p q)
      (rectangleRadius a b rows) := by
  refine (fft2_radius a b ha hb rows col rowSize rowOk colSize colOk p q hp hq layout).mono
    (rectangle_radius_le _ _ _ _ ?_)
  intro i hi
  rw [layout i hi]
  exact (fft_radius _ _ (rowSize i hi) hb (rowOk i hi) q hq).norm_le.trans
    (add_le_add_left (Exact.fft_norm _ _ _ hq) _)

end

#print axioms fft2_input_error
#print axioms fft2_radius
#print axioms ApproxAt.coordinates

end Library.Numerics.Fourier.Fft
