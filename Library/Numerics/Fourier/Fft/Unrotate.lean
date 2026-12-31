module

public import Library.Numerics.Fourier.Fft.Hermitian
public import Library.Numerics.Fourier.Fft.RealBins

@[expose] public section

namespace Library.Numerics.Fourier.Fft

open CodeLib.IEEE64 (value Finite)
open LeanExe.ProofKit.F64Approx LeanExe.Dialect Finset
open scoped ComplexConjugate

set_option exponentiation.threshold 4096

namespace Packed

noncomputable def joinError (M E : ℝ) : ℝ :=
  rotationError M M (error M E) (error M E)

theorem joinError_le {M E : ℝ} (hm : 0 ≤ M) (he : 0 ≤ E) :
    joinError M E ≤ 50 * M / 2^53 + 3 * E + 1 / 2^1071 := by
  unfold joinError rotationError error halfError
  linarith

/-- The two half sums together fit below the butterfly's input limit even
when either bin reaches the mass limit. -/
theorem half_norms {x y : ℂ} {M : ℝ} (hx : ‖x‖ ≤ M) (hy : ‖y‖ ≤ M) :
    ‖(x + conj y) / 2‖ + ‖(x - conj y) / (2 * Complex.I)‖ ≤ 3 * M / 2 := by
  have pos := (norm_nonneg _).trans hx
  have para : ‖x + conj y‖ ^ 2 + ‖x - conj y‖ ^ 2 = 2 * (‖x‖ ^ 2 + ‖y‖ ^ 2) := by
    simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im,
      Complex.sub_re, Complex.sub_im, Complex.conj_re, Complex.conj_im]
    ring
  rw [norm_div, norm_div, norm_mul, Complex.norm_I, Complex.norm_ofNat, mul_one, ← add_div]
  apply div_le_div_of_nonneg_right _ (by norm_num)
  rw [← sq_le_sq₀ (by positivity) (by positivity)]
  nlinarith [sq_nonneg (‖x + conj y‖ - ‖x - conj y‖), pow_le_pow_left₀ (norm_nonneg _) hx 2,
    pow_le_pow_left₀ (norm_nonneg _) hy 2]

theorem unrotate {ar ai br bi : Float} {x y : ℂ} {M E : ℝ}
    (ha : PairApprox (ar, ai) x E) (hb : PairApprox (br, bi) y E)
    (hx : ‖x‖ ≤ M) (hy : ‖y‖ ≤ M) (limit : M ≤ 2^1000) (err : E ≤ 2^997)
    {m k : ℕ} (hm : m < 28) (hk : k < 2^m) :
    let t := (table (m+1))[k]!
    PairApprox (rotateAdd (even ar ai br bi) (odd ar ai br bi) (t.1, -t.2) true)
      ((x + conj y) / 2 - Exact.itwiddle (m+1) k * ((x - conj y) / (2 * Complex.I)))
      (joinError M E) := by
  have a : ‖(x + conj y) / 2‖ ≤ M := by
    rw [norm_div, Complex.norm_ofNat]
    linarith [norm_add_le x (conj y), Complex.norm_conj y]
  have b : ‖(x - conj y) / (2 * Complex.I)‖ ≤ M := by
    rw [norm_div, norm_mul, Complex.norm_I, Complex.norm_ofNat]
    linarith [norm_sub_le x (conj y), Complex.norm_conj y]
  have ok : ‖(x + conj y) / 2‖ + error M E +
      (‖(x - conj y) / (2 * Complex.I)‖ + error M E) ≤ 2^1001 := by
    unfold error halfError
    linarith [half_norms hx hy]
  obtain ⟨p, q⟩ := unpack ha hb hx hy (by linarith)
  let t := (table (m+1))[k]!
  let w := Exact.itwiddle (m+1) k
  obtain ⟨hc, hs⟩ := table_approx_tight (m+1) k hm
    (by rw [pow_succ, Nat.mul_div_cancel _ (by decide)]; exact hk)
  have c : FApprox t.1 w.re (15 / 2^53) := by
    rw [show w = conj (Exact.twiddle (m+1) k) from (Exact.conjugate_phase _ _).symm,
      Complex.conj_re]
    exact hc
  have s : FApprox (-t.2) (-w.im) (15 / 2^53) := by
    rw [show w = conj (Exact.twiddle (m+1) k) from (Exact.conjugate_phase _ _).symm,
      Complex.conj_im]
    exact fapprox_neg hs
  have u : ‖w‖ = 1 := by
    rw [show w = conj (Exact.twiddle (m+1) k) from (Exact.conjugate_phase _ _).symm,
      Complex.norm_conj, norm_twiddle]
  have result := rotateAdd_approx (t := (t.1, -t.2)) p q c s u le_rfl le_rfl ok 1 (by decide)
  rw [pow_one, neg_one_mul, neg_mul, ← sub_eq_add_neg] at result
  refine ⟨result.1, result.2.1, result.2.2.trans ?_⟩
  unfold joinError error rotationError
  linarith

#print axioms joinError_le
#print axioms unrotate

end Packed

end Library.Numerics.Fourier.Fft
