module

public import Library.Numerics.Fourier.Fft.Product

@[expose] public section

namespace Library.Numerics.Fourier.Fft

open LeanExe.ProofKit.F64Approx

set_option exponentiation.threshold 4096

noncomputable def normalizationError (d M E : ℝ) :=
  2 * ((M + E) / d / 2 ^ 53 + 1 / 2 ^ 1075) + E / d

theorem PairApprox.divide {a b n : Float} {z : ℂ} {d M E : ℝ}
    (h : PairApprox (a, b) z E) (hz : ‖z‖ ≤ M) (safe : M + E ≤ 2 ^ 1002)
    (number : FApprox n d 0) (one : 1 ≤ d) :
    PairApprox (a / n, b / n) (z / d) (normalizationError d M E) := by
  have hb : ‖cpx a b‖ ≤ M + E := h.norm_le.trans (add_le_add_left hz _)
  have pos : 0 < d := by linarith
  have max : (M + E) / d < 2 ^ 1022 := by
    rw [div_lt_iff₀ pos]
    linarith
  have div {x : Float} {v : ℝ} (hv : FApprox x v 0) (le : |v| ≤ M + E) :
      FApprox (x / n) (v / d) ((M + E) / d / 2 ^ 53 + 1 / 2 ^ 1075) := by
    have t := fapprox_div hv number (M + E) d le (by rw [abs_of_pos pos]) pos
      ((M + E) / d) (by simp) max
    simpa using t
  have ha : FApprox a (cpx a b).re 0 := ⟨h.1, by rw [cpx_re]; simp⟩
  have hi : FApprox b (cpx a b).im 0 := ⟨h.2.1, by rw [cpx_im]; simp⟩
  have both : PairApprox (a/n, b/n) (cpx a b / d) (2 * ((M + E) / d / 2 ^ 53 + 1 / 2 ^ 1075)) := by
    apply PairApprox.of_coordinates
    · rw [Complex.div_ofReal_re]
      exact div ha ((Complex.abs_re_le_norm _).trans hb)
    · rw [Complex.div_ofReal_im]
      exact div hi ((Complex.abs_im_le_norm _).trans hb)
  apply both.transfer
  rw [← sub_div, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos pos]
  exact div_le_div_of_nonneg_right h.2.2 pos.le

#print axioms PairApprox.divide

end Library.Numerics.Fourier.Fft
