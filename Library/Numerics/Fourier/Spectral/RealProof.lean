module

public import Library.Numerics.Fourier.Spectral.Spec

@[expose] public section

/-!
The calculus of the finite spectral sum.  `zhat_eq` writes Mathlib's coefficient as
`(1/L) ∫₀ᴸ z(s) e^(-2πiks/L) ds`.  Each term `R_k ζ_k e^(2πikx/L)` has the derivative
`(2πik/L) R_k ζ_k e^(2πikx/L)`, so `hasDerivAt_spectralSum` gives `S_m' = S_(m+1)` for every `m`
and `iteratedDeriv_spectralSum` the `m`-th derivative of `S_0` as `S_m`, with no hypothesis on
`L` or on the coefficients.  The real and imaginary parts follow (`hasDerivAt_re`,
`hasDerivAt_im`), and `jetOn_re` and `jetOn_im` state that intervals that contain the parts of
`S_0`, `S_1`, and `S_2` at every point of a cell form a jet that encloses the part of `S_0` there,
in the sense of the interval jets' `JetOn`.  `mode_parts` writes
the parts of one term with `ω = 2πk/L` and `c = R_k ζ_k`: `Re = c.re cos(ωx) - c.im sin(ωx)`,
`Im = c.re sin(ωx) + c.im cos(ωx)`, the factor `iω` maps `(Re, Im)` to `(-ω Im, ω Re)`, and
`(iω)²` to `(-ω² Re, -ω² Im)`.  `sum_modes` indexes the modes `k = -K, …, K` by `j = k + K`.
-/

namespace Library.Numerics.Fourier.Spectral

open Complex (I)

/-- Mathlib's coefficient on `[0, L]` is `(1/L) ∫₀ᴸ z(s) e^(-2πiks/L) ds`. -/
theorem zhat_eq (L : ℝ) (hL : 0 < L) (z : ℝ → ℂ) (k : ℤ) :
    zhat L hL z k =
      (1 / L : ℂ) * ∫ s in (0 : ℝ)..L, Complex.exp (-(2 * Real.pi * I * k * s / L)) * z s := by
  rw [zhat, fourierCoeffOn_eq_integral z k hL, sub_zero]
  simp only [fourier_coe_apply, smul_eq_mul, Complex.real_smul]
  congr 1
  · push_cast; ring
  · congr 1
    funext s
    congr 1
    congr 1
    push_cast
    ring

/-- `d/dx e^(2πikx/L) = (2πik/L) e^(2πikx/L)`. -/
theorem hasDerivAt_mode (L : ℝ) (k : ℤ) (x : ℝ) :
    HasDerivAt (fun y : ℝ => Complex.exp (2 * Real.pi * I * k * y / L))
      (2 * Real.pi * I * k / L * Complex.exp (2 * Real.pi * I * k * x / L)) x := by
  have h := (((hasDerivAt_id x).ofReal_comp).const_mul (2 * Real.pi * I * k / L)).cexp
  have e : (fun y : ℝ => Complex.exp (2 * Real.pi * I * k * y / L)) =
      fun y : ℝ => Complex.exp (2 * Real.pi * I * k / L * ((id y : ℝ) : ℂ)) := by
    funext y; congr 1; simp only [id]; ring
  rw [e]
  convert h using 1
  simp only [id, Complex.ofReal_one, mul_one]
  rw [mul_comm]
  congr 2
  ring

/-- `S_m' = S_(m+1)`: each term's derivative has one more factor `2πik/L`. -/
theorem hasDerivAt_spectralSum (L : ℝ) (K : ℕ) (R ζ : ℤ → ℂ) (m : ℕ) (x : ℝ) :
    HasDerivAt (spectralSum L K R ζ m) (spectralSum L K R ζ (m + 1) x) x := by
  unfold spectralSum
  apply HasDerivAt.fun_sum
  intro k _
  have h := (hasDerivAt_mode L k x).const_mul (R k * ζ k * (2 * Real.pi * I * k / L) ^ m)
  convert h using 1
  ring

/-- The `m`-th derivative of `S_0` is `S_m`: the term of mode `k` has the factor `(2πik/L)^m`. -/
theorem iteratedDeriv_spectralSum (L : ℝ) (K : ℕ) (R ζ : ℤ → ℂ) (m : ℕ) :
    iteratedDeriv m (spectralSum L K R ζ 0) = spectralSum L K R ζ m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [iteratedDeriv_succ, ih]
    funext x
    exact (hasDerivAt_spectralSum L K R ζ m x).deriv

theorem hasDerivAt_re (L : ℝ) (K : ℕ) (R ζ : ℤ → ℂ) (m : ℕ) (x : ℝ) :
    HasDerivAt (fun y => (spectralSum L K R ζ m y).re) (spectralSum L K R ζ (m + 1) x).re x := by
  exact Complex.reCLM.hasFDerivAt.comp_hasDerivAt x (hasDerivAt_spectralSum L K R ζ m x)

theorem hasDerivAt_im (L : ℝ) (K : ℕ) (R ζ : ℤ → ℂ) (m : ℕ) (x : ℝ) :
    HasDerivAt (fun y => (spectralSum L K R ζ m y).im) (spectralSum L K R ζ (m + 1) x).im x := by
  exact Complex.imCLM.hasFDerivAt.comp_hasDerivAt x (hasDerivAt_spectralSum L K R ζ m x)

open Library.Numerics.Interval Library.Numerics.Interval.Jets in
/-- A jet whose intervals contain `Re S_0`, `Re S_1`, and `Re S_2` at every point of `[a, b]`
encloses `Re S_0` on the cell. -/
theorem jetOn_re (J : Jet2) (a b L : ℝ) (K : ℕ) (R ζ : ℤ → ℂ)
    (h : ∀ x ∈ Set.Icc a b, Contains J.val (spectralSum L K R ζ 0 x).re ∧
      Contains J.d1 (spectralSum L K R ζ 1 x).re ∧ Contains J.d2 (spectralSum L K R ζ 2 x).re) :
    JetOn J a b fun x => (spectralSum L K R ζ 0 x).re :=
  ⟨fun x => (spectralSum L K R ζ 1 x).re, fun x => (spectralSum L K R ζ 2 x).re, fun x hx =>
    ⟨Filter.Eventually.of_forall fun y => hasDerivAt_re L K R ζ 0 y, hasDerivAt_re L K R ζ 1 x,
      (h x hx).1, (h x hx).2.1, (h x hx).2.2⟩⟩

open Library.Numerics.Interval Library.Numerics.Interval.Jets in
/-- A jet whose intervals contain `Im S_0`, `Im S_1`, and `Im S_2` at every point of `[a, b]`
encloses `Im S_0` on the cell. -/
theorem jetOn_im (J : Jet2) (a b L : ℝ) (K : ℕ) (R ζ : ℤ → ℂ)
    (h : ∀ x ∈ Set.Icc a b, Contains J.val (spectralSum L K R ζ 0 x).im ∧
      Contains J.d1 (spectralSum L K R ζ 1 x).im ∧ Contains J.d2 (spectralSum L K R ζ 2 x).im) :
    JetOn J a b fun x => (spectralSum L K R ζ 0 x).im :=
  ⟨fun x => (spectralSum L K R ζ 1 x).im, fun x => (spectralSum L K R ζ 2 x).im, fun x hx =>
    ⟨Filter.Eventually.of_forall fun y => hasDerivAt_im L K R ζ 0 y, hasDerivAt_im L K R ζ 1 x,
      (h x hx).1, (h x hx).2.1, (h x hx).2.2⟩⟩

/-- Conjugate symmetry: when `R_(-k) = conj R_k` and `ζ_(-k) = conj ζ_k` for every mode `|k| ≤ K`,
as for the coefficients of a real function and the multipliers of an operator that maps real
functions to real functions, every `S_m(x)` is real. -/
theorem spectralSum_im_eq_zero (L : ℝ) (K : ℕ) (R ζ : ℤ → ℂ)
    (hR : ∀ k ∈ Finset.Icc (-(K : ℤ)) K, R (-k) = (starRingEnd ℂ) (R k))
    (hζ : ∀ k ∈ Finset.Icc (-(K : ℤ)) K, ζ (-k) = (starRingEnd ℂ) (ζ k))
    (m : ℕ) (x : ℝ) : (spectralSum L K R ζ m x).im = 0 := by
  have hmode : ∀ k ∈ Finset.Icc (-(K : ℤ)) K, R (-k) * ζ (-k) * (2 * Real.pi * I * ((-k : ℤ) : ℂ) / L) ^ m *
      Complex.exp (2 * Real.pi * I * ((-k : ℤ) : ℂ) * x / L) =
      (starRingEnd ℂ) (R k * ζ k * (2 * Real.pi * I * (k : ℂ) / L) ^ m *
        Complex.exp (2 * Real.pi * I * (k : ℂ) * x / L)) := by
    intro k hk
    rw [hR k hk, hζ k hk, map_mul, map_mul, map_mul, map_pow, ← Complex.exp_conj]
    congr 3
    · simp [Complex.conj_ofReal, map_ofNat]
    · simp [Complex.conj_ofReal, map_ofNat]
  have hneg : spectralSum L K R ζ m x = (starRingEnd ℂ) (spectralSum L K R ζ m x) := by
    unfold spectralSum
    rw [map_sum]
    refine Finset.sum_nbij' (fun k => -k) (fun k => -k) ?_ ?_ ?_ ?_ ?_
    · intro k hk
      rw [Finset.mem_Icc] at hk ⊢
      omega
    · intro k hk
      rw [Finset.mem_Icc] at hk ⊢
      omega
    · intro k _
      exact neg_neg k
    · intro k _
      exact neg_neg k
    · intro k hk
      have hk' : -k ∈ Finset.Icc (-(K : ℤ)) K := by
        rw [Finset.mem_Icc] at hk ⊢
        omega
      have := hmode (-k) hk'
      simp only [neg_neg] at this
      exact this
  have := congrArg Complex.im hneg
  rw [Complex.conj_im] at this
  linarith

/-- The term of mode `k` with the factor of the `m`-th derivative. -/
noncomputable def mode (L : ℝ) (R ζ : ℤ → ℂ) (m : ℕ) (x : ℝ) (k : ℤ) : ℂ :=
  R k * ζ k * (2 * Real.pi * I * k / L) ^ m * Complex.exp (2 * Real.pi * I * k * x / L)

theorem mode_eq (L : ℝ) (R ζ : ℤ → ℂ) (m : ℕ) (x : ℝ) (k : ℤ) :
    mode L R ζ m x k = R k * ζ k * (((2 * Real.pi * k / L : ℝ) : ℂ) * I) ^ m *
      (Real.cos (2 * Real.pi * k / L * x) + Real.sin (2 * Real.pi * k / L * x) * I) := by
  unfold mode
  rw [Complex.ofReal_cos, Complex.ofReal_sin, ← Complex.exp_mul_I]
  push_cast
  congr 2
  · ring
  · ring

/-- The parts of one term: with `ω = 2πk/L`, `C = cos(ωx)`, `Sn = sin(ωx)`, and `c = R_k ζ_k`, the
term without a factor is `(c.re C - c.im Sn) + i (c.re Sn + c.im C)`; the factor `iω` maps the parts
`(u, v)` to `(-ω v, ω u)`, and `(iω)²` to `(-ω² u, -ω² v)`. -/
theorem mode_parts (L : ℝ) (R ζ : ℤ → ℂ) (x : ℝ) (k : ℤ) (ω C Sn : ℝ)
    (hω : ω = 2 * Real.pi * k / L) (hC : C = Real.cos (ω * x)) (hS : Sn = Real.sin (ω * x)) :
    (mode L R ζ 0 x k).re = (R k * ζ k).re * C - (R k * ζ k).im * Sn ∧
    (mode L R ζ 0 x k).im = (R k * ζ k).re * Sn + (R k * ζ k).im * C ∧
    (mode L R ζ 1 x k).re = -(ω * (mode L R ζ 0 x k).im) ∧
    (mode L R ζ 1 x k).im = ω * (mode L R ζ 0 x k).re ∧
    (mode L R ζ 2 x k).re = -(ω * ω * (mode L R ζ 0 x k).re) ∧
    (mode L R ζ 2 x k).im = -(ω * ω * (mode L R ζ 0 x k).im) := by
  have e : ∀ m, mode L R ζ m x k = R k * ζ k * ((ω : ℂ) * I) ^ m * ((C : ℂ) + (Sn : ℂ) * I) := by
    intro m
    subst hC hS hω
    rw [mode_eq]
  simp only [e]
  generalize R k * ζ k = c
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp only [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, pow_zero, pow_one, pow_two, Complex.one_re,
      Complex.one_im] <;> ring

/-- The modes `k = -K, …, K` indexed by `j = k + K < 2 K + 1`. -/
theorem sum_modes (K : ℕ) (f : ℤ → ℂ) :
    ∑ k ∈ Finset.Icc (-(K : ℤ)) K, f k = ∑ j ∈ Finset.range (2 * K + 1), f ((j : ℤ) - K) := by
  symm
  refine Finset.sum_nbij' (fun j => (j : ℤ) - K) (fun k => (k + K).toNat) ?_ ?_ ?_ ?_ ?_
  · intro j hj
    rw [Finset.mem_range] at hj
    rw [Finset.mem_Icc]
    omega
  · intro k hk
    rw [Finset.mem_Icc] at hk
    rw [Finset.mem_range]
    omega
  · intro j _
    omega
  · intro k hk
    rw [Finset.mem_Icc] at hk
    omega
  · intro j _
    rfl

/-- The parts of `S_m(x)` as sums of the parts of the terms over `j < 2 K + 1`. -/
theorem spectralSum_parts (L : ℝ) (K : ℕ) (R ζ : ℤ → ℂ) (m : ℕ) (x : ℝ) :
    (spectralSum L K R ζ m x).re =
        ∑ j ∈ Finset.range (2 * K + 1), (mode L R ζ m x ((j : ℤ) - K)).re ∧
      (spectralSum L K R ζ m x).im =
        ∑ j ∈ Finset.range (2 * K + 1), (mode L R ζ m x ((j : ℤ) - K)).im := by
  have h : spectralSum L K R ζ m x =
      ∑ j ∈ Finset.range (2 * K + 1), mode L R ζ m x ((j : ℤ) - K) := by
    rw [spectralSum, ← sum_modes K (mode L R ζ m x)]
    rfl
  rw [h, Complex.re_sum, Complex.im_sum]
  exact ⟨rfl, rfl⟩

end Library.Numerics.Fourier.Spectral
