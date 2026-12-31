module

public import LeanExe.ProofKit.F64Approx
public import Mathlib.Analysis.Complex.Basic

@[expose] public section

/-!
The error of one butterfly in binary64, in the modulus of complex numbers.  `cpx a b` is the
complex number of two floats.  `dot2` bounds the rounded `a c + b d` and `a c - b d` of finite
floats, and `butterfly` bounds the floats `u ± w v` of a butterfly by the errors of its operands
`u` and `v`, the error of the factor `w`, and the rounding.  The bound multiplies the error of `v`
by the factor's modulus, so that the errors of the stages add instead of growing by `√2` per stage,
as a bound on the real and imaginary parts separately would.
-/

namespace Library.Numerics.Fourier.Fft

open CodeLib.IEEE64 (value Finite)
open LeanExe.ProofKit.F64Approx

set_option exponentiation.threshold 4096

/-- The complex number of two floats. -/
noncomputable def cpx (a b : Float) : ℂ := ⟨value a.toBits, value b.toBits⟩

theorem cpx_re (a b : Float) : (cpx a b).re = value a.toBits := rfl

theorem cpx_im (a b : Float) : (cpx a b).im = value b.toBits := rfl

/-- The rounded `a c + b d` and `a c - b d` of finite floats with `|a|, |b| ≤ V` and
`|c|, |d| ≤ C`. -/
theorem dot2 (a b c d : Float) (V C : ℝ) (ha : Finite a.toBits) (hb : Finite b.toBits)
    (hc : Finite c.toBits) (hd : Finite d.toBits) (haV : |value a.toBits| ≤ V)
    (hbV : |value b.toBits| ≤ V) (hcC : |value c.toBits| ≤ C) (hdC : |value d.toBits| ≤ C)
    (hVC : V * C ≤ 2 ^ 1010) :
    FApprox (a * c + b * d) (value a.toBits * value c.toBits + value b.toBits * value d.toBits)
        (17 / 4 * (V * C) / 2 ^ 53 + 3 / 2 ^ 1075) ∧
      FApprox (a * c - b * d) (value a.toBits * value c.toBits - value b.toBits * value d.toBits)
        (17 / 4 * (V * C) / 2 ^ 53 + 3 / 2 ^ 1075) := by
  have hV : 0 ≤ V := (abs_nonneg _).trans haV
  have hC : 0 ≤ C := (abs_nonneg _).trans hcC
  have hVC0 : 0 ≤ V * C := mul_nonneg hV hC
  have hmax : V * C < 2 ^ 1022 := by linarith [show (2 : ℝ) ^ 1010 < 2 ^ 1022 by norm_num]
  have hp1 := fapprox_mul (approx_self _ ha) (approx_self _ hc) V C haV hcC (V * C) (by simp)
    hmax
  have hp2 := fapprox_mul (approx_self _ hb) (approx_self _ hd) V C hbV hdC (V * C) (by simp)
    hmax
  have hp1' : FApprox (a * c) (value a.toBits * value c.toBits) (V * C / 2 ^ 53 + 1 / 2 ^ 1075) :=
    hp1.mono (le_of_eq (by ring))
  have hp2' : FApprox (b * d) (value b.toBits * value d.toBits) (V * C / 2 ^ 53 + 1 / 2 ^ 1075) :=
    hp2.mono (le_of_eq (by ring))
  have hac : |value a.toBits * value c.toBits| ≤ V * C := by
    rw [abs_mul]; exact mul_le_mul haV hcC (abs_nonneg _) hV
  have hbd : |value b.toBits * value d.toBits| ≤ V * C := by
    rw [abs_mul]; exact mul_le_mul hbV hdC (abs_nonneg _) hV
  have hB : 2 * (V * C) + 2 * (V * C / 2 ^ 53 + 1 / 2 ^ 1075) < 2 ^ 1023 := by
    have : V * C / 2 ^ 53 ≤ 2 ^ 1010 / 2 ^ 53 := div_le_div_of_nonneg_right hVC (by positivity)
    have : (2 : ℝ) * 2 ^ 1010 + 2 * (2 ^ 1010 / 2 ^ 53 + 1 / 2 ^ 1075) < 2 ^ 1023 := by norm_num
    linarith
  have he : (V * C / 2 ^ 53 + 1 / 2 ^ 1075) + (V * C / 2 ^ 53 + 1 / 2 ^ 1075) +
      (2 * (V * C) + 2 * (V * C / 2 ^ 53 + 1 / 2 ^ 1075)) / 2 ^ 53 ≤
      17 / 4 * (V * C) / 2 ^ 53 + 3 / 2 ^ 1075 := by
    have : V * C / 2 ^ 53 / 2 ^ 53 ≤ V * C / 2 ^ 55 := by
      rw [div_div]; exact div_le_div_of_nonneg_left hVC0 (by positivity) (by norm_num)
    have : (2 : ℝ) / 2 ^ 1075 / 2 ^ 53 ≤ 1 / 2 ^ 1075 := by norm_num
    field_simp
    nlinarith
  constructor
  · refine (fapprox_add hp1' hp2' _ ?_ hB).mono he
    have := abs_add_le (value a.toBits * value c.toBits) (value b.toBits * value d.toBits)
    linarith
  · refine (fapprox_sub hp1' hp2' _ ?_ hB).mono he
    have := abs_sub (value a.toBits * value c.toBits) (value b.toBits * value d.toBits)
    linarith

/-- A bound on both coordinates gives a bound on the complex error. -/
theorem factor_norm {c sn : Float} {W : ℂ} {ε δ : ℝ}
    (hc : FApprox c W.re ε) (hs : FApprox sn (-W.im) ε)
    (hδ : 0 ≤ δ) (h : 2 * ε ^ 2 ≤ δ ^ 2) :
    ‖(⟨value c.toBits, -value sn.toBits⟩ : ℂ) - W‖ ≤ δ := by
  rw [← sq_le_sq₀ (norm_nonneg _) hδ, Complex.sq_norm, Complex.normSq_apply, ← sq, ← sq]
  change (value c.toBits - W.re) ^ 2 + (-value sn.toBits - W.im) ^ 2 ≤ _
  rw [show -value sn.toBits - W.im = -(value sn.toBits - -W.im) by ring, neg_sq]
  have hε := (abs_nonneg _).trans hc.2
  have hr := (sq_le_sq₀ (abs_nonneg _) hε).mpr hc.2
  have hi := (sq_le_sq₀ (abs_nonneg _) hε).mpr hs.2
  rw [sq_abs] at hr hi
  linarith

/-- The modulus error `δ` of the factor enters the propagated error once. -/
theorem butterfly_of_norm (ar ai vr vi c sn : Float) (U V W : ℂ) (EU EV mU mV : ℝ) (e : ℕ) (he : e < 2)
    (har : Finite ar.toBits) (hai : Finite ai.toBits) (hvr : Finite vr.toBits)
    (hvi : Finite vi.toBits) (hc : FApprox c W.re (1 / 2 ^ 48)) (hs : FApprox sn (-W.im) (1 / 2 ^ 48))
    (hW : ‖W‖ = 1) (hU : ‖cpx ar ai - U‖ ≤ EU) (hV : ‖cpx vr vi - V‖ ≤ EV) (hUm : ‖U‖ ≤ mU)
    (hVm : ‖V‖ ≤ mV) (hbig : mU + EU + (mV + EV) ≤ 2 ^ 1001)
    (δ : ℝ) (hWd : ‖(⟨value c.toBits, -value sn.toBits⟩ : ℂ) - W‖ ≤ δ) :
    Finite (if e = 0 then ar + (vr * c + vi * sn) else ar - (vr * c + vi * sn)).toBits ∧
      Finite (if e = 0 then ai + (vi * c - vr * sn) else ai - (vi * c - vr * sn)).toBits ∧
      ‖cpx (if e = 0 then ar + (vr * c + vi * sn) else ar - (vr * c + vi * sn))
          (if e = 0 then ai + (vi * c - vr * sn) else ai - (vi * c - vr * sn)) -
        (U + (-1) ^ e * W * V)‖ ≤
        EU + (1 + δ) * EV + mV * δ + (2 * (mU + EU) + 13 * (mV + EV)) / 2 ^ 53 +
          7 / 2 ^ 1075 := by
  have hEU : 0 ≤ EU := (norm_nonneg _).trans hU
  have hEV : 0 ≤ EV := (norm_nonneg _).trans hV
  have hmU : 0 ≤ mU := (norm_nonneg _).trans hUm
  have hmV : 0 ≤ mV := (norm_nonneg _).trans hVm
  set A := mU + EU with hA
  set Vb := mV + EV with hVb
  have hu : ‖cpx ar ai‖ ≤ A := by
    have := norm_sub_norm_le (cpx ar ai) U
    linarith
  have hv : ‖cpx vr vi‖ ≤ Vb := by
    have := norm_sub_norm_le (cpx vr vi) V
    linarith
  have har' : |value ar.toBits| ≤ A := (Complex.abs_re_le_norm _).trans hu
  have hai' : |value ai.toBits| ≤ A := (Complex.abs_im_le_norm _).trans hu
  have hvr' : |value vr.toBits| ≤ Vb := (Complex.abs_re_le_norm _).trans hv
  have hvi' : |value vi.toBits| ≤ Vb := (Complex.abs_im_le_norm _).trans hv
  have hWre : |W.re| ≤ 1 := hW ▸ Complex.abs_re_le_norm W
  have hWim : |W.im| ≤ 1 := hW ▸ Complex.abs_im_le_norm W
  have hc' : |value c.toBits| ≤ 1 + 1 / 2 ^ 48 := by
    have := hc.mag; linarith
  have hs' : |value sn.toBits| ≤ 1 + 1 / 2 ^ 48 := by
    have := hs.mag; rw [abs_neg] at this; linarith
  have hVb0 : 0 ≤ Vb := by positivity
  have hA0 : 0 ≤ A := by positivity
  have hVC : Vb * (1 + 1 / 2 ^ 48) ≤ 2 ^ 1010 := by
    have : Vb ≤ 2 ^ 1001 := by linarith
    nlinarith
  obtain ⟨hyr, -⟩ := dot2 vr vi c sn Vb (1 + 1 / 2 ^ 48) hvr hvi hc.1 hs.1 hvr' hvi' hc' hs' hVC
  obtain ⟨-, hyi⟩ := dot2 vi vr c sn Vb (1 + 1 / 2 ^ 48) hvi hvr hc.1 hs.1 hvi' hvr' hc' hs' hVC
  set εy := 17 / 4 * (Vb * (1 + 1 / 2 ^ 48)) / 2 ^ 53 + 3 / 2 ^ 1075 with hεy
  set yr := value vr.toBits * value c.toBits + value vi.toBits * value sn.toBits with hyrd
  set yi := value vi.toBits * value c.toBits - value vr.toBits * value sn.toBits with hyid
  have hyr' : |yr| ≤ 2 * Vb * (1 + 1 / 2 ^ 48) := by
    have h1 := abs_add_le (value vr.toBits * value c.toBits) (value vi.toBits * value sn.toBits)
    rw [abs_mul, abs_mul] at h1
    nlinarith [abs_nonneg (value vr.toBits), abs_nonneg (value vi.toBits),
      abs_nonneg (value c.toBits), abs_nonneg (value sn.toBits)]
  have hyi' : |yi| ≤ 2 * Vb * (1 + 1 / 2 ^ 48) := by
    have h1 := abs_sub (value vi.toBits * value c.toBits) (value vr.toBits * value sn.toBits)
    rw [abs_mul, abs_mul] at h1
    nlinarith [abs_nonneg (value vr.toBits), abs_nonneg (value vi.toBits),
      abs_nonneg (value c.toBits), abs_nonneg (value sn.toBits)]
  have hεy0 : 0 ≤ εy := by positivity
  have hεyb : εy ≤ 2 ^ 1000 := by
    rw [hεy]
    have : Vb * (1 + 1 / 2 ^ 48) / 2 ^ 53 ≤ 2 ^ 1010 / 2 ^ 53 :=
      div_le_div_of_nonneg_right hVC (by positivity)
    have : (17 : ℝ) / 4 * (2 ^ 1010 / 2 ^ 53) + 3 / 2 ^ 1075 ≤ 2 ^ 1000 := by norm_num
    have : 17 / 4 * (Vb * (1 + 1 / 2 ^ 48)) / 2 ^ 53 = 17 / 4 * (Vb * (1 + 1 / 2 ^ 48) / 2 ^ 53) := by
      ring
    linarith
  set B := A + 2 * Vb * (1 + 1 / 2 ^ 48) + εy with hB
  have hBmax : B < 2 ^ 1023 := by
    rw [hB]
    have : A ≤ 2 ^ 1001 := by linarith
    have : Vb ≤ 2 ^ 1001 := by linarith
    nlinarith
  -- the four rounded outputs
  have o1 := fapprox_add (approx_self _ har) hyr B (by
    have := abs_add_le (value ar.toBits) yr; linarith) hBmax
  have o2 := fapprox_sub (approx_self _ har) hyr B (by
    have := abs_sub (value ar.toBits) yr; linarith) hBmax
  have o3 := fapprox_add (approx_self _ hai) hyi B (by
    have := abs_add_le (value ai.toBits) yi; linarith) hBmax
  have o4 := fapprox_sub (approx_self _ hai) hyi B (by
    have := abs_sub (value ai.toBits) yi; linarith) hBmax
  set εo := 0 + εy + B / 2 ^ 53 with hεo
  -- the rounding of the outputs in the modulus
  have hround : 2 * εo ≤ (2 * A + 13 * Vb) / 2 ^ 53 + 7 / 2 ^ 1075 := by
    have key : 2 * εo = (17 / 2 * (1 + 1 / 2 ^ 48) * (1 + 1 / 2 ^ 53) + 4 * (1 + 1 / 2 ^ 48)) *
        (Vb / 2 ^ 53) + 2 * (A / 2 ^ 53) + 6 * (1 + 1 / 2 ^ 53) * (1 / 2 ^ 1075) := by
      rw [hεo, hB, hεy]; ring
    have tgt : (2 * A + 13 * Vb) / 2 ^ 53 + 7 / 2 ^ 1075 =
        13 * (Vb / 2 ^ 53) + 2 * (A / 2 ^ 53) + 7 * (1 / 2 ^ 1075) := by ring
    have hc1 : (17 / 2 * (1 + 1 / 2 ^ 48) * (1 + 1 / 2 ^ 53) + 4 * (1 + 1 / 2 ^ 48) : ℝ) ≤ 13 := by
      norm_num
    have hc2 : (6 * (1 + 1 / 2 ^ 53) : ℝ) ≤ 7 := by norm_num
    have hX : 0 ≤ Vb / 2 ^ 53 := by positivity
    rw [key, tgt]
    have := mul_le_mul_of_nonneg_right hc1 hX
    have := mul_le_mul_of_nonneg_right hc2 (show (0 : ℝ) ≤ 1 / 2 ^ 1075 by positivity)
    linarith
  -- the exact part
  set W' : ℂ := ⟨value c.toBits, -value sn.toBits⟩ with hW'
  have hW'n : ‖W'‖ ≤ 1 + δ := by
    have := norm_le_norm_add_norm_sub' W' W
    linarith
  have hprod : cpx vr vi * W' = ⟨yr, yi⟩ := by
    apply Complex.ext
    · simp only [Complex.mul_re, cpx_re, cpx_im, hW', hyrd]; ring
    · simp only [Complex.mul_im, cpx_re, cpx_im, hW', hyid]; ring
  have hσ : ‖((-1 : ℂ) ^ e)‖ = 1 := by simp
  have hexact : ‖(cpx ar ai + (-1) ^ e * (cpx vr vi * W')) - (U + (-1) ^ e * W * V)‖ ≤
      EU + (1 + δ) * EV + mV * δ := by
    have hsplit : (cpx ar ai + (-1) ^ e * (cpx vr vi * W')) - (U + (-1) ^ e * W * V) =
        (cpx ar ai - U) + (-1) ^ e * ((cpx vr vi - V) * W' + V * (W' - W)) := by ring
    rw [hsplit]
    have h0 := norm_add_le (cpx ar ai - U) ((-1) ^ e * ((cpx vr vi - V) * W' + V * (W' - W)))
    rw [norm_mul, hσ, one_mul] at h0
    have h3 := norm_add_le ((cpx vr vi - V) * W') (V * (W' - W))
    rw [norm_mul, norm_mul] at h3
    have h1 : ‖cpx vr vi - V‖ * ‖W'‖ ≤ EV * (1 + δ) :=
      mul_le_mul hV hW'n (norm_nonneg _) hEV
    have h2 : ‖V‖ * ‖W' - W‖ ≤ mV * δ :=
      mul_le_mul hVm hWd (norm_nonneg _) hmV
    linarith
  rw [hprod] at hexact
  rcases (by omega : e = 0 ∨ e = 1) with rfl | rfl
  · simp only [ite_true, pow_zero, one_mul] at hexact ⊢
    refine ⟨o1.1, o3.1, ?_⟩
    have hr : ‖cpx (ar + (vr * c + vi * sn)) (ai + (vi * c - vr * sn)) -
        (cpx ar ai + ⟨yr, yi⟩)‖ ≤ 2 * εo := by
      refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
      have e1 : (cpx (ar + (vr * c + vi * sn)) (ai + (vi * c - vr * sn)) -
          (cpx ar ai + ⟨yr, yi⟩)).re = value (ar + (vr * c + vi * sn)).toBits -
            (value ar.toBits + yr) := rfl
      have e2 : (cpx (ar + (vr * c + vi * sn)) (ai + (vi * c - vr * sn)) -
          (cpx ar ai + ⟨yr, yi⟩)).im = value (ai + (vi * c - vr * sn)).toBits -
            (value ai.toBits + yi) := rfl
      rw [e1, e2]
      linarith [o1.2, o3.2]
    have := norm_sub_le_norm_sub_add_norm_sub
      (cpx (ar + (vr * c + vi * sn)) (ai + (vi * c - vr * sn))) (cpx ar ai + ⟨yr, yi⟩)
      (U + W * V)
    linarith
  · simp only [one_ne_zero, ite_false, pow_one, neg_mul, one_mul] at hexact ⊢
    refine ⟨o2.1, o4.1, ?_⟩
    have hr : ‖cpx (ar - (vr * c + vi * sn)) (ai - (vi * c - vr * sn)) -
        (cpx ar ai + -⟨yr, yi⟩)‖ ≤ 2 * εo := by
      refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
      have e1 : (cpx (ar - (vr * c + vi * sn)) (ai - (vi * c - vr * sn)) -
          (cpx ar ai + -⟨yr, yi⟩)).re = value (ar - (vr * c + vi * sn)).toBits -
            (value ar.toBits - yr) := by
        simp only [Complex.sub_re, Complex.add_re, Complex.neg_re, cpx_re]; ring
      have e2 : (cpx (ar - (vr * c + vi * sn)) (ai - (vi * c - vr * sn)) -
          (cpx ar ai + -⟨yr, yi⟩)).im = value (ai - (vi * c - vr * sn)).toBits -
            (value ai.toBits - yi) := by
        simp only [Complex.sub_im, Complex.add_im, Complex.neg_im, cpx_im]; ring
      rw [e1, e2]
      linarith [o2.2, o4.2]
    have := norm_sub_le_norm_sub_add_norm_sub
      (cpx (ar - (vr * c + vi * sn)) (ai - (vi * c - vr * sn))) (cpx ar ai + -⟨yr, yi⟩)
      (U + -(W * V))
    linarith

/-- One butterfly.  For finite floats `u = cpx ar ai` and `v = cpx vr vi` within `EU` and `EV` of
`U` and `V`, with `‖U‖ ≤ mU` and `‖V‖ ≤ mV`, and a factor `cpx c (-sn)` whose parts lie within
`2 ^ -48` of those of `W`, `‖W‖ = 1`, the rounded `u + w v` for `e = 0` and `u - w v` for `e = 1`
are finite and lie within
`EU + (1 + 2 ^ -47) EV + mV / 2 ^ 47 + (2 (mU + EU) + 13 (mV + EV)) / 2 ^ 53 + 7 / 2 ^ 1075`
of `U + (-1) ^ e W V`. -/
theorem butterfly (ar ai vr vi c sn : Float) (U V W : ℂ) (EU EV mU mV : ℝ) (e : ℕ) (he : e < 2)
    (har : Finite ar.toBits) (hai : Finite ai.toBits) (hvr : Finite vr.toBits)
    (hvi : Finite vi.toBits) (hc : FApprox c W.re (1 / 2 ^ 48)) (hs : FApprox sn (-W.im) (1 / 2 ^ 48))
    (hW : ‖W‖ = 1) (hU : ‖cpx ar ai - U‖ ≤ EU) (hV : ‖cpx vr vi - V‖ ≤ EV) (hUm : ‖U‖ ≤ mU)
    (hVm : ‖V‖ ≤ mV) (hbig : mU + EU + (mV + EV) ≤ 2 ^ 1001) :
    Finite (if e = 0 then ar + (vr * c + vi * sn) else ar - (vr * c + vi * sn)).toBits ∧
      Finite (if e = 0 then ai + (vi * c - vr * sn) else ai - (vi * c - vr * sn)).toBits ∧
      ‖cpx (if e = 0 then ar + (vr * c + vi * sn) else ar - (vr * c + vi * sn))
          (if e = 0 then ai + (vi * c - vr * sn) else ai - (vi * c - vr * sn)) -
        (U + (-1) ^ e * W * V)‖ ≤
        EU + (1 + 1 / 2 ^ 47) * EV + mV / 2 ^ 47 + (2 * (mU + EU) + 13 * (mV + EV)) / 2 ^ 53 +
          7 / 2 ^ 1075 := by
  have hd := factor_norm (δ := 1 / 2 ^ 47) hc hs (by norm_num) (by norm_num)
  simpa only [show mV / 2 ^ 47 = mV * (1 / 2 ^ 47) by ring] using
    butterfly_of_norm ar ai vr vi c sn U V W EU EV mU mV e he har hai hvr hvi hc hs
      hW hU hV hUm hVm hbig _ hd

#print axioms butterfly_of_norm
#print axioms butterfly

end Library.Numerics.Fourier.Fft
