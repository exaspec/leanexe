module

public import Library.Numerics.Fourier.Fft.Inverse
public import Library.Numerics.Fourier.Fft.Unpack

@[expose] public section

namespace Library.Numerics.Fourier.Fft

open CodeLib.IEEE64 (value Finite)
open LeanExe.ProofKit.F64Approx LeanExe.Dialect Finset
open scoped ComplexConjugate

set_option exponentiation.threshold 4096

theorem Exact.inverse_conj (m : ℕ) (x y : ℕ → ℂ) (h : ∀ j < 2 ^ m, y j = conj (x j))
    (k : ℕ) (hk : k < 2 ^ m) :
    ifft m x k = conj (fft m y k) / 2 ^ m := by
  have root : conj (twiddle m 1) = itwiddle m 1 := by
    rw [twiddle, itwiddle, ← Complex.exp_conj]
    simp [map_ofNat]
  rw [ifft_eq_idft _ _ _ hk, fft_eq_dft _ _ _ hk, dft_eq_dftRing, idft_eq_dftRing,
    dftRing, dftRing, map_sum]
  congr 1
  exact sum_congr rfl fun j hj => by
    rw [map_mul, map_pow, root, h j (mem_range.mp hj), starRingEnd_self_apply]

theorem Exact.ifft_diff (m : ℕ) (x y : ℕ → ℂ) (k : ℕ) (hk : k < 2 ^ m) :
    ‖ifft m x k - ifft m y k‖ ≤ (∑ j ∈ range (2 ^ m), ‖x j - y j‖) / 2 ^ m := by
  rw [ifft_eq_idft _ _ _ hk, ifft_eq_idft _ _ _ hk, idft_eq_dftRing, idft_eq_dftRing,
    ← sub_div, norm_div, norm_pow, Complex.norm_ofNat]
  have root := congrArg norm (twiddle_mul_itwiddle m)
  rw [norm_mul, norm_twiddle, one_mul, norm_one] at root
  exact div_le_div_of_nonneg_right (transform_diff root _ _ _ _) (by positivity)

noncomputable def scaleError (m : ℕ) (M E : ℝ) : ℝ :=
  2 * ((M + E) / 2 ^ m / 2 ^ 53 + 1 / 2 ^ 1075) + E / 2 ^ m

noncomputable def inverseRadius (xs : Array Float) (m : ℕ) : ℝ :=
  scaleError m (∑ j ∈ range (2 ^ m), ‖sig xs j‖) (radius xs m)

theorem divide_pair {a b : Float} {z : ℂ} {m : ℕ} {M E : ℝ} (hm : m ≤ 28)
    (h : PairApprox (a, b) z E) (hz : ‖z‖ ≤ M) (safe : M + E ≤ 2 ^ 1001) :
    let n := (UInt64.ofNat (2 ^ m)).toFloat
    PairApprox (a / n, -b / n) (conj z / 2 ^ m) (scaleError m M E) := by
  have hp : 2 ^ m ≤ 2 ^ 28 := Nat.pow_le_pow_right (by decide) hm
  have hw : (UInt64.ofNat (2 ^ m)).toNat = 2 ^ m := toNat_ofNat_lt (by omega)
  let n := (UInt64.ofNat (2 ^ m)).toFloat
  have ne : FApprox n (2 ^ m) 0 := by
    have t := Reductions.Binary64.toFloat_exact (UInt64.ofNat (2 ^ m)) (by rw [hw]; omega)
    rw [hw] at t
    push_cast at t
    exact t
  have hb : ‖cpx a b‖ ≤ M + E :=
    (norm_le_norm_add_norm_sub z _).trans (add_le_add hz (by rw [norm_sub_rev]; exact h.2.2))
  have pos : (0 : ℝ) < 2 ^ m := by positivity
  have max : (M + E) / 2 ^ m < 2 ^ 1022 := by
    rw [div_lt_iff₀ pos]
    have h1 : (1 : ℝ) ≤ 2 ^ m := one_le_pow₀ (by norm_num)
    linarith
  have div {x : Float} {v : ℝ} (hv : FApprox x v 0) (le : |v| ≤ M + E) :
      FApprox (x / n) (v / 2 ^ m) ((M + E) / 2 ^ m / 2 ^ 53 + 1 / 2 ^ 1075) := by
    have t := fapprox_div hv ne (M + E) (2 ^ m) le (by rw [abs_of_pos pos]) pos
      ((M + E) / 2 ^ m) (by simp) max
    simpa using t
  have ha : FApprox a (cpx a b).re 0 := ⟨h.1, by rw [cpx_re]; simp⟩
  have hi : FApprox b (cpx a b).im 0 := ⟨h.2.1, by rw [cpx_im]; simp⟩
  have r := div ha ((Complex.abs_re_le_norm _).trans hb)
  have i := div (fapprox_neg hi) (by rw [abs_neg]; exact (Complex.abs_im_le_norm _).trans hb)
  have both : PairApprox (a/n, -b/n) (conj (cpx a b) / 2 ^ m)
      (2 * ((M + E) / 2 ^ m / 2 ^ 53 + 1 / 2 ^ 1075)) := by
    rw [show (2 : ℂ) ^ m = ((2 ^ m : ℝ) : ℂ) by push_cast; rfl]
    apply PairApprox.of_coordinates
    · rw [Complex.div_ofReal_re, Complex.conj_re]
      exact r
    · rw [Complex.div_ofReal_im, Complex.conj_im]
      exact i
  apply both.transfer
  rw [← sub_div, ← map_sub, norm_div, Complex.norm_conj, norm_pow, Complex.norm_ofNat]
  exact div_le_div_of_nonneg_right h.2.2 pos.le

private theorem inverse_get {m : ℕ} {xs : Array Float} (hm : m ≤ 28)
    (sz : xs.size = 2 * 2 ^ m) (ok : massOk xs 0 xs.size.toUInt64 = true)
    {k : ℕ} (hk : k < 2 ^ m) :
    let z := core (Fft.conj xs) m
    let n := (UInt64.ofNat (2 ^ m)).toFloat
    ((ifft xs)[2*k]!, (ifft xs)[2*k+1]!) = (z[2*k]! / n, -z[2*k+1]! / n) := by
  have hp : 2 ^ m ≤ 2 ^ 28 := Nat.pow_le_pow_right (by decide) hm
  have hys : (core (Fft.conj xs) m).size = 2 * 2 ^ m := by
    rw [core, bufs_size _ _ _ (by rw [copy, build_size]), two_pow_toNat _ (by omega)]
  have hfft : coreWith Float64.Trig.invPi Float64.Trig.halfPi
      (Fft.conj xs) (UInt64.ofNat (2 ^ m)) (UInt64.ofNat m) = core (Fft.conj xs) m := by
    rw [coreWith_eq _ _ _ m (by omega)]; rfl
  have hlg := (loop_map (core (Fft.conj xs) m) (fun i y => if i % 2 == 0 then
      y / (UInt64.ofNat (2 ^ m)).toFloat
      else -y / (UInt64.ofNat (2 ^ m)).toFloat) (by omega)).2
  have test (i : ℕ) (hi : i < 2 ^ 63) : (UInt64.ofNat i % 2 == 0) = true ↔ i % 2 = 0 := by
    rw [beq_iff_eq, ← UInt64.toNat_inj, UInt64.toNat_mod, toNat_ofNat_lt (by omega)]
    rfl
  dsimp only
  rw [ifft, ifftWith_accepted _ _ xs m sz (by omega) ok, hfft,
    hlg (2 * k) (by omega), hlg (2 * k + 1) (by omega),
    ite_eq_left ((test _ (by omega)).mpr (by omega)),
    ite_eq_right (mt (test _ (by omega)).mp (by omega))]

theorem ifft_radius (xs : Array Float) (m : ℕ) (sz : xs.size = 2 * 2 ^ m) (hm : m ≤ 28)
    (ok : massOk xs 0 xs.size.toUInt64 = true) (k : ℕ) (hk : k < 2 ^ m) :
    ApproxAt (ifft xs) k (Exact.ifft m (sig xs) k) (inverseRadius xs m) := by
  have hp : 2 ^ m ≤ 2 ^ 28 := Nat.pow_le_pow_right (by decide) hm
  have hok : massOk xs (UInt64.ofNat 0) (UInt64.ofNat xs.size) = true := by
    simpa [size_toUInt64 xs (by omega)] using ok
  obtain ⟨hfin, mass⟩ := massOk_sound xs 0 xs.size (by omega) (by omega) hok
  have hf := forall_mem_of_get xs hfin
  rw [sz, mass_pairs] at mass
  let y := Fft.conj xs
  have eq (j : ℕ) (hj : j < 2 ^ m) : sig y j = conj (sig xs j) := by
    obtain ⟨r, i⟩ := conj_values xs (by omega) hf j (by omega)
    exact Complex.ext r i
  have ms : (∑ j ∈ range (2 ^ m), ‖sig y j‖) = ∑ j ∈ range (2 ^ m), ‖sig xs j‖ :=
    sum_congr rfl fun j hj => by rw [eq j (mem_range.mp hj), Complex.norm_conj]
  have sum : (∑ j ∈ range (2 ^ m), ‖sig xs j‖) ≤ 2 ^ 1000 := by
    rw [← mass_total]
    exact (mass_total_le _ _).trans (by simpa using mass)
  have hY := core_radius y m hm (conj_finite xs (by omega) hf)
    (by rw [mass_total, ms]; exact sum) k hk
  rw [show radius y m = radius xs m by rw [radius, radius, ms]] at hY
  have bound := Exact.fft_norm m (sig y) k hk
  rw [ms] at bound
  have approx : PairApprox ((core y m)[2*k]!, (core y m)[2*k+1]!)
      (Exact.fft m (sig y) k) (radius xs m) := ⟨hY.re, hY.im, hY.error⟩
  have step := divide_pair hm approx bound (by linarith [radius_le hm sum])
  rw [Exact.inverse_conj _ _ _ eq k hk]
  dsimp only [y] at step
  rw [← inverse_get hm sz ok hk] at step
  exact ⟨step.1, step.2.1, step.2.2⟩

theorem ifft_propagate (xs : Array Float) (m : ℕ) (sz : xs.size = 2 * 2 ^ m) (hm : m ≤ 28)
    (ok : massOk xs 0 xs.size.toUInt64 = true)
    (x : ℕ → ℂ) (E : ℕ → ℝ) (err : ∀ j < 2 ^ m, ‖sig xs j - x j‖ ≤ E j)
    (k : ℕ) (hk : k < 2 ^ m) :
    ApproxAt (ifft xs) k (Exact.ifft m x k)
      (inverseRadius xs m + (∑ j ∈ range (2 ^ m), E j) / 2 ^ m) :=
  (ifft_radius xs m sz hm ok k hk).transfer ((Exact.ifft_diff m _ x k hk).trans
    (div_le_div_of_nonneg_right (sum_le_sum fun j hj => err j (mem_range.mp hj)) (by positivity)))

#print axioms ifft_propagate

end Library.Numerics.Fourier.Fft
