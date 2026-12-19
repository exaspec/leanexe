module

public import Library.Numerics.Fourier.Layer.Input
public import Library.Numerics.Fourier.Spectral.Example

@[expose] public section

/-!
The one-mode analytic example.  On `[0, 1]`, the input `z(x) = sin(2πx)` has the coefficients
`ẑ_1 = -i/2`, `ẑ_(-1) = i/2`, and 0 at every other mode (`coeff_sin`, from the integrals of
`e^(2πimx)` over a period), and it is the series of the coefficient boxes `sinRe` and `sinIm`
(`trigSeries_sin`).  With the multipliers `R_0 = 1` and `R_(±1) = 1/2`, the spectral term is
`(1/2) sin(2πx)`, so the exact layer is `tanh((w + 1/2) sin(2πx) + b)` (`layer_sin`).
`oneMode_sound` states that when `trigJets` and `fourierLayer` accept this input on a mesh of
`[0, 1]`, the output jets enclose that function and its first two derivatives on every cell.
-/

namespace Library.Numerics.Fourier.Layer

open CodeLib.IEEE64 (value Finite)
open Library.Numerics.Interval Library.Numerics.Interval.Jets
open Library.Numerics.Fourier.Spectral
open Library.Numerics.Integration (node)
open Library.Numerics.Integration.Fourier (coeff)
open Complex (I)

set_option exponentiation.threshold 4096

/-- The coefficients of `sin(2πx)` on `[0, 1]`. -/
noncomputable def sinCoeff (k : ℤ) : ℂ := if k = 1 then -I / 2 else if k = -1 then I / 2 else 0

/-- `∫₀¹ e^(2πims) ds` is 1 for `m = 0` and 0 for every other integer `m`. -/
theorem integral_mode (m : ℤ) :
    ∫ s in (0 : ℝ)..1, Complex.exp (2 * Real.pi * I * m * s) = if m = 0 then 1 else 0 := by
  split_ifs with hm
  · subst hm; simp
  · have hc : (2 * Real.pi * I * m : ℂ) ≠ 0 := by
      have : (m : ℂ) ≠ 0 := by exact_mod_cast hm
      have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
      exact mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero hpi) Complex.I_ne_zero) this
    have h := integral_exp_mul_complex (a := 0) (b := 1) hc
    rw [show (2 * Real.pi * I * m : ℂ) * ((1 : ℝ) : ℂ) = (m : ℂ) * (2 * Real.pi * I) by
      push_cast; ring, Complex.exp_int_mul_two_pi_mul_I] at h
    simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, sub_self, zero_div] at h
    exact h

/-- The Fourier coefficients of `sin(2πx)` on `[0, 1]`. -/
theorem coeff_sin (k : ℤ) : coeff (fun s => Real.sin (2 * Real.pi * s)) 1 k = sinCoeff k := by
  have h : ∀ s : ℝ, ((Real.sin (2 * Real.pi * s) : ℝ) : ℂ) *
      Complex.exp (-2 * Real.pi * I * k * s / ((1 : ℝ) : ℂ)) =
      I / 2 * (Complex.exp (2 * Real.pi * I * ((-1 - k : ℤ) : ℂ) * s) -
        Complex.exp (2 * Real.pi * I * ((1 - k : ℤ) : ℂ) * s)) := by
    intro s
    rw [Complex.ofReal_sin, Complex.sin]
    have e1 : Complex.exp (-(((2 * Real.pi * s : ℝ) : ℂ) * I)) *
        Complex.exp (-2 * Real.pi * I * k * s / ((1 : ℝ) : ℂ)) =
        Complex.exp (2 * Real.pi * I * ((-1 - k : ℤ) : ℂ) * s) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    have e2 : Complex.exp (((2 * Real.pi * s : ℝ) : ℂ) * I) *
        Complex.exp (-2 * Real.pi * I * k * s / ((1 : ℝ) : ℂ)) =
        Complex.exp (2 * Real.pi * I * ((1 - k : ℤ) : ℂ) * s) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    rw [← e1, ← e2]
    ring_nf
  unfold coeff
  simp only []
  rw [intervalIntegral.integral_congr fun s _ => h s, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _), integral_mode, integral_mode]
  unfold sinCoeff
  simp only [Complex.ofReal_one, div_one, one_mul]
  by_cases h1 : k = 1
  · subst h1; norm_num; ring_nf
  · by_cases h2 : k = -1
    · subst h2; norm_num
    · rw [ite_eq_right (show ¬(-1 - k = 0) by omega), ite_eq_right (show ¬(1 - k = 0) by omega),
        ite_eq_right h1, ite_eq_right h2]
      ring

/-- The sum over the modes `-1, 0, 1`. -/
theorem sum_three (f : ℤ → ℂ) :
    ∑ k ∈ Finset.Icc (-((1 : ℕ) : ℤ)) (1 : ℕ), f k = f (-1) + f 0 + f 1 := by
  have hI : Finset.Icc (-((1 : ℕ) : ℤ)) (1 : ℕ) = {-1, 0, 1} := by decide
  rw [hI, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
  ring

/-- The phases of the modes `-1`, `0`, and `1` on the period 1. -/
theorem phases (x : ℝ) :
    2 * (Real.pi : ℂ) * I * ((-1 : ℤ) : ℂ) * (x : ℂ) / ((1 : ℝ) : ℂ) =
        -(((2 * Real.pi * x : ℝ) : ℂ) * I) ∧
      2 * (Real.pi : ℂ) * I * ((0 : ℤ) : ℂ) * (x : ℂ) / ((1 : ℝ) : ℂ) = 0 ∧
      2 * (Real.pi : ℂ) * I * ((1 : ℤ) : ℂ) * (x : ℂ) / ((1 : ℝ) : ℂ) =
        ((2 * Real.pi * x : ℝ) : ℂ) * I := by
  refine ⟨?_, ?_, ?_⟩ <;> push_cast <;> ring

/-- `c (i/2) e^(-iθ) + c (-i/2) e^(iθ) = c sin θ`. -/
theorem sin_pair (θ : ℝ) (c : ℂ) :
    c * (I / 2) * Complex.exp (-((θ : ℂ) * I)) + c * (-I / 2) * Complex.exp ((θ : ℂ) * I) =
      c * ((Real.sin θ : ℝ) : ℂ) := by
  rw [Complex.ofReal_sin, Complex.sin]
  ring_nf

/-- `sin(2πx)` is the series of its coefficients. -/
theorem trigSeries_sin (x : ℝ) : trigSeries 1 1 sinCoeff x = Real.sin (2 * Real.pi * x) := by
  have h : spectralSum 1 1 (fun _ => 1) sinCoeff 0 x = ((Real.sin (2 * Real.pi * x) : ℝ) : ℂ) := by
    obtain ⟨e1, e0, e2⟩ := phases x
    unfold spectralSum
    rw [sum_three, e1, e0, e2]
    have s1 : sinCoeff (-1) = I / 2 := by simp [sinCoeff]
    have s0 : sinCoeff 0 = 0 := by simp [sinCoeff]
    have s2 : sinCoeff 1 = -I / 2 := by simp [sinCoeff]
    rw [s1, s0, s2]
    have := sin_pair (2 * Real.pi * x) 1
    simp only [one_mul, pow_zero, mul_one, zero_mul, add_zero] at this ⊢
    exact this
  unfold trigSeries
  rw [h, Complex.ofReal_re]

/-- The multipliers `R_0 = 1` and `R_(±1) = 1/2`. -/
theorem halfMult (k : ℤ) (hk : k ∈ Finset.Icc (-((1 : ℕ) : ℤ)) (1 : ℕ)) :
    mult #[0.5, 1.0, 0.5] #[0.0, 0.0, 0.0] 1 k = if k = 0 then 1 else 1 / 2 := by
  rw [Finset.mem_Icc] at hk
  obtain rfl | rfl | rfl : k = -1 ∨ k = 0 ∨ k = 1 := by omega
  · have e1 : (#[0.5, 1.0, 0.5] : Array Float)[((-1 : ℤ) + (1 : ℕ)).toNat]! = 0.5 := rfl
    have e2 : (#[0.0, 0.0, 0.0] : Array Float)[((-1 : ℤ) + (1 : ℕ)).toNat]! = 0.0 := rfl
    rw [mult, e1, e2, half_value.2, zero_lit_value.2]
    apply Complex.ext <;> simp
  · have e1 : (#[0.5, 1.0, 0.5] : Array Float)[((0 : ℤ) + (1 : ℕ)).toNat]! = 1.0 := rfl
    have e2 : (#[0.0, 0.0, 0.0] : Array Float)[((0 : ℤ) + (1 : ℕ)).toNat]! = 0.0 := rfl
    rw [mult, e1, e2, one_value.2, zero_lit_value.2]
    apply Complex.ext <;> simp
  · have e1 : (#[0.5, 1.0, 0.5] : Array Float)[((1 : ℤ) + (1 : ℕ)).toNat]! = 0.5 := rfl
    have e2 : (#[0.0, 0.0, 0.0] : Array Float)[((1 : ℤ) + (1 : ℕ)).toNat]! = 0.0 := rfl
    rw [mult, e1, e2, half_value.2, zero_lit_value.2]
    apply Complex.ext <;> simp

/-- The exact layer of the example: `tanh((w + 1/2) sin(2πx) + b)`. -/
theorem layer_sin (w b x : ℝ) :
    layer 1 w b 1 (mult #[0.5, 1.0, 0.5] #[0.0, 0.0, 0.0] 1) (fun s => Real.sin (2 * Real.pi * s)) x =
      Real.tanh ((w + 1 / 2) * Real.sin (2 * Real.pi * x) + b) := by
  have hc : coeff (fun s => Real.sin (2 * Real.pi * s)) 1 = sinCoeff := funext coeff_sin
  have h : spectralSum 1 1 (mult #[0.5, 1.0, 0.5] #[0.0, 0.0, 0.0] 1) sinCoeff 0 x =
      (((1 / 2 : ℝ) * Real.sin (2 * Real.pi * x) : ℝ) : ℂ) := by
    obtain ⟨e1, e0, e2⟩ := phases x
    unfold spectralSum
    rw [sum_three, e1, e0, e2, halfMult (-1) (by decide), halfMult 0 (by decide),
      halfMult 1 (by decide)]
    have s1 : sinCoeff (-1) = I / 2 := by simp [sinCoeff]
    have s0 : sinCoeff 0 = 0 := by simp [sinCoeff]
    have s2 : sinCoeff 1 = -I / 2 := by simp [sinCoeff]
    rw [s1, s0, s2]
    simp only [show ((-1 : ℤ) = 0) ↔ False by decide, show ((1 : ℤ) = 0) ↔ False by decide,
      ite_false, ite_true, pow_zero, mul_one, zero_mul, mul_zero, add_zero]
    simp only [Complex.ofReal_mul, Complex.ofReal_sin, Complex.ofReal_div, Complex.ofReal_one,
      Complex.ofReal_ofNat]
    rw [Complex.sin]
    ring_nf
  unfold layer
  rw [hc, h, Complex.ofReal_re]
  congr 1
  ring

/-- The real parts of the coefficient boxes of `sin(2πx)`. -/
def sinRe : Array Float := #[0.0, 0.0, 0.0]

/-- The imaginary parts: `1/2` at `k = -1`, 0 at `k = 0`, `-1/2` at `k = 1`. -/
def sinIm : Array Float := #[0.5, 0.0, -0.5]

theorem sinCoeff_in : CoeffIn sinRe sinRe sinIm sinIm 1 sinCoeff := by
  have hn := (neg_value half_value.1).2
  intro k hk
  rw [Finset.mem_Icc] at hk
  obtain rfl | rfl | rfl : k = -1 ∨ k = 0 ∨ k = 1 := by omega
  · have e1 : sinRe[((-1 : ℤ) + (1 : ℕ)).toNat]! = 0.0 := rfl
    have e2 : sinIm[((-1 : ℤ) + (1 : ℕ)).toNat]! = 0.5 := rfl
    simp only [e1, e2, zero_lit_value.2, half_value.2, sinCoeff]
    norm_num
  · have e1 : sinRe[((0 : ℤ) + (1 : ℕ)).toNat]! = 0.0 := rfl
    have e2 : sinIm[((0 : ℤ) + (1 : ℕ)).toNat]! = 0.0 := rfl
    simp only [e1, e2, zero_lit_value.2, sinCoeff]
    norm_num
  · have e1 : sinRe[((1 : ℤ) + (1 : ℕ)).toNat]! = 0.0 := rfl
    have e2 : sinIm[((1 : ℤ) + (1 : ℕ)).toNat]! = -0.5 := rfl
    simp only [e1, e2, zero_lit_value.2, hn, half_value.2, sinCoeff]
    norm_num

/-- **The one-mode analytic example.**  On a mesh `xs` of `[0, 1]` of fewer than `2^29` points,
when `trigJets` accepts the boxes of `sin(2πx)` and `fourierLayer` accepts their jets with the
multipliers `R_0 = 1` and `R_(±1) = 1/2`, the output jets enclose `tanh((w + 1/2) sin(2πx) + b)`
with its first two derivatives on every cell, and at every real point of `[0, 1]` some cell's
intervals contain the three values. -/
theorem oneMode_sound (xs : Array Float) (w b : Float) (h0 : xs.size < 2 ^ 29)
    (hin : (trigJets xs 1.0 sinRe sinRe sinIm sinIm).status = 0)
    (hs : let q := trigJets xs 1.0 sinRe sinRe sinIm sinIm
      (fourierLayer xs q.vlo q.vhi q.d1lo q.d1hi q.d2lo q.d2hi 1.0 w b #[0.5, 1.0, 0.5]
        #[0.0, 0.0, 0.0]).status = 0) :
    let q := trigJets xs 1.0 sinRe sinRe sinIm sinIm
    let r := fourierLayer xs q.vlo q.vhi q.d1lo q.d1hi q.d2lo q.d2hi 1.0 w b #[0.5, 1.0, 0.5]
      #[0.0, 0.0, 0.0]
    let y := fun x => Real.tanh ((value w.toBits + 1 / 2) * Real.sin (2 * Real.pi * x) +
      value b.toBits)
    (∀ i < xs.size - 1, JetOn (cellAt r.vlo r.vhi r.d1lo r.d1hi r.d2lo r.d2hi i) (node xs i)
      (node xs (i + 1)) y) ∧
    ∀ x ∈ Set.Icc 0 1, ∃ i < xs.size - 1, x ∈ Set.Icc (node xs i) (node xs (i + 1)) ∧
      Contains (cellAt r.vlo r.vhi r.d1lo r.d1hi r.d2lo r.d2hi i).val (y x) ∧
      Contains (cellAt r.vlo r.vhi r.d1lo r.d1hi r.d2lo r.d2hi i).d1 (deriv y x) ∧
      Contains (cellAt r.vlo r.vhi r.d1lo r.d1hi r.d2lo r.d2hi i).d2 (deriv (deriv y) x) := by
  intro q r y
  have h := trigLayer_sound xs 1.0 w b sinRe sinRe sinIm sinIm #[0.5, 1.0, 0.5] #[0.0, 0.0, 0.0] h0
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hin hs sinCoeff
    sinCoeff_in
  have e : layer (value (1.0 : Float).toBits) (value w.toBits) (value b.toBits)
      ((#[0.5, 1.0, 0.5] : Array Float).size / 2)
      (mult #[0.5, 1.0, 0.5] #[0.0, 0.0, 0.0] ((#[0.5, 1.0, 0.5] : Array Float).size / 2))
      (trigSeries (value (1.0 : Float).toBits) (sinRe.size / 2) sinCoeff) = y := by
    funext x
    rw [one_value.2, show (#[0.5, 1.0, 0.5] : Array Float).size / 2 = 1 by decide,
      show sinRe.size / 2 = 1 by decide]
    have hz : trigSeries 1 1 sinCoeff = fun s => Real.sin (2 * Real.pi * s) :=
      funext trigSeries_sin
    rw [hz, layer_sin]
  rw [← e]
  rw [one_value.2] at h ⊢
  exact h

end Library.Numerics.Fourier.Layer
