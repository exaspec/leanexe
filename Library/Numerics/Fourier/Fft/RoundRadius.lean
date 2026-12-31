module

public import Library.Numerics.Fourier.Fft.InverseRadius
public import Library.Numerics.Fourier.Fft.Rectangle

@[expose] public section

namespace Library.Numerics.Fourier.Fft

open CodeLib.IEEE64 (value Finite)
open LeanExe.ProofKit.F64Approx LeanExe.Dialect Finset
open scoped ComplexConjugate

set_option exponentiation.threshold 4096

theorem inverseRadius_le (xs : Array Float) (m : ℕ) (hm : m ≤ 28) :
    inverseRadius xs m ≤ ((36 * m + 3) / 2 ^ 53) *
      (∑ j ∈ range (2 ^ m), ‖sig xs j‖) / 2 ^ m + 1 / 2 ^ 1071 := by
  unfold inverseRadius scaleError radius
  set M := ∑ j ∈ range (2 ^ m), ‖sig xs j‖
  have pos : 0 ≤ M := sum_nonneg fun _ _ => norm_nonneg _
  have h : (m : ℝ) ≤ 28 := by exact_mod_cast hm
  have hN : (0 : ℝ) < 2 ^ m := by positivity
  have hsmall := mul_le_mul_of_nonneg_right h pos
  field_simp
  linarith

theorem round_bound (m : ℕ) (hm : m ≤ 28) (M : ℝ) (pos : 0 ≤ M) :
    let E := (m : ℝ) * (36 / 2 ^ 53) * M + 2 ^ m / 2 ^ 1072
    (36 * m + 3) / 2 ^ 53 * (M + E) + 1 / 2 ^ 1071 + E ≤
      (72 * m + 4) / 2 ^ 53 * M + 2 ^ m / 2 ^ 1070 := by
  have h : (m : ℝ) ≤ 28 := by exact_mod_cast hm
  have h0 : (0 : ℝ) ≤ m := Nat.cast_nonneg _
  have h1 : (1 : ℝ) ≤ 2 ^ m := one_le_pow₀ (by norm_num)
  have hmM := mul_le_mul_of_nonneg_right h pos
  have hm2 := mul_le_mul_of_nonneg_right
    (mul_self_le_mul_self h0 h) pos
  have hmN := mul_le_mul_of_nonneg_right h (by positivity : (0 : ℝ) ≤ 2 ^ m)
  dsimp only
  linarith

/-- A complex round trip on accepted data.  The bound depends on the original input alone. -/
theorem roundtrip_radius (xs : Array Float) (m : ℕ) (sz : xs.size = 2 * 2 ^ m) (hm : m ≤ 28)
    (ok : massOk xs 0 xs.size.toUInt64 = true)
    (back : massOk (fft xs) 0 (fft xs).size.toUInt64 = true)
    (k : ℕ) (hk : k < 2 ^ m) :
    ApproxAt (ifft (fft xs)) k (sig xs k) ((72 * m + 4) / 2 ^ 53 *
      (∑ j ∈ range (2 ^ m), ‖sig xs j‖) + 2 ^ m / 2 ^ 1070) := by
  let M := ∑ j ∈ range (2 ^ m), ‖sig xs j‖
  have pos : 0 ≤ M := sum_nonneg fun _ _ => norm_nonneg _
  have fftsz : (fft xs).size = 2 * 2 ^ m := fftWith_size _ _ _ _ sz (by omega) ok
  have f := fft_radius xs m sz hm ok
  have u := ifft_propagate (fft xs) m fftsz hm back (Exact.fft m (sig xs))
    (fun _ => radius xs m) (fun j hj => (f j hj).error) k hk
  have hN : (2 : ℝ) ^ m ≠ 0 := by positivity
  rw [Exact.ifft_fft _ _ _ hk, sum_const, card_range, nsmul_eq_mul,
    Nat.cast_pow, Nat.cast_ofNat, mul_div_cancel_left₀ _ hN] at u
  have mass : (∑ j ∈ range (2 ^ m), ‖sig (fft xs) j‖) ≤ 2 ^ m * (M + radius xs m) := by
    have h := sum_le_sum (s := range (2 ^ m)) (f := fun j => ‖sig (fft xs) j‖)
      (g := fun _ => M + radius xs m) (fun j hj =>
        (f j (mem_range.mp hj)).norm_le.trans (add_le_add_left
          (Exact.fft_norm _ _ j (mem_range.mp hj)) _))
    simpa only [sum_const, card_range, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat] using h
  apply u.mono
  refine (add_le_add_left (inverseRadius_le _ _ hm) _).trans ?_
  apply le_trans _ (round_bound m hm M pos)
  apply add_le_add_left
  apply add_le_add_left
  rw [div_le_iff₀ (by positivity : (0 : ℝ) < 2 ^ m), mul_assoc, mul_comm (M + _)]
  exact mul_le_mul_of_nonneg_left mass (by positivity)

theorem roundtrip_ready (xs : Array Float) (m : ℕ) (sz : xs.size = 2 * 2 ^ m)
    (hm : m ≤ 28) (fin : ∀ v ∈ xs, Finite v.toBits)
    (small : (∑ j ∈ range (2 ^ m), ‖sig xs j‖) ≤ 2 ^ 970) :
    massOk xs 0 xs.size.toUInt64 = true ∧
      massOk (fft xs) 0 (fft xs).size.toUInt64 = true := by
  have hp : 2 ^ m ≤ 2 ^ 28 := Nat.pow_le_pow_right (by decide) hm
  have ok : massOk xs 0 xs.size.toUInt64 = true := by
    apply Rectangle.accept_signal _ hm sz _ (small.trans (by norm_num))
    exact fun j _ => ⟨Reductions.Binary64.finite_get xs fin _, Reductions.Binary64.finite_get xs fin _⟩
  have size : (fft xs).size = 2 * 2 ^ m := fftWith_size _ _ _ _ sz (by omega) ok
  have h := fft_radius _ _ sz hm ok
  have bound : radius xs m ≤ 2 ^ 960 := radius_le hm (small.trans (by norm_num))
  have back : massOk (fft xs) 0 (fft xs).size.toUInt64 = true := by
    apply fft_accepts _ m size hm
    · apply forall_mem_of_get
      intro i hi
      have u := h (i / 2) (by omega)
      rw [zero_add]
      rcases (show i = 2 * (i / 2) ∨ i = 2 * (i / 2) + 1 by omega) with e | e
      · rw [e]; exact u.re
      · rw [e]; exact u.im
    · apply le_trans (b := ∑ _j ∈ range (2 ^ m), (2 : ℝ) * (2 ^ 970 + 2 ^ 960))
      · apply sum_le_sum
        intro j hj
        have q := (h j (mem_range.mp hj)).norm_le.trans
          (add_le_add ((Exact.fft_norm _ _ _ (mem_range.mp hj)).trans small) bound)
        rw [two_mul (2 ^ 970 + 2 ^ 960 : ℝ)]
        exact add_le_add ((Complex.abs_re_le_norm _).trans q) ((Complex.abs_im_le_norm _).trans q)
      · rw [sum_const, card_range, nsmul_eq_mul]
        have hp' : ((2 ^ m : ℕ) : ℝ) ≤ 2 ^ 28 := by exact_mod_cast hp
        linarith
  exact ⟨ok, back⟩

theorem roundtrip_complete (xs : Array Float) (m : ℕ) (sz : xs.size = 2 * 2 ^ m)
    (hm : m ≤ 28) (fin : ∀ v ∈ xs, Finite v.toBits)
    (small : (∑ j ∈ range (2 ^ m), ‖sig xs j‖) ≤ 2 ^ 970) :
    (ifft (fft xs)).size = xs.size ∧ ∀ k < 2 ^ m,
      ApproxAt (ifft (fft xs)) k (sig xs k) ((72 * m + 4) / 2 ^ 53 *
        (∑ j ∈ range (2 ^ m), ‖sig xs j‖) + 2 ^ m / 2 ^ 1070) := by
  obtain ⟨ok, back⟩ := roundtrip_ready xs m sz hm fin small
  have size : (fft xs).size = 2 * 2 ^ m := fftWith_size _ _ _ _ sz (by omega) ok
  exact ⟨(ifftWith_size _ _ _ _ size (by omega) back).trans sz.symm,
    roundtrip_radius xs m sz hm ok back⟩

#print axioms roundtrip_complete
#print axioms inverseRadius_le
#print axioms roundtrip_radius

end Library.Numerics.Fourier.Fft
