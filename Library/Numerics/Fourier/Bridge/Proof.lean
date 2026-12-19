module

public import Library.Numerics.Fourier.Bridge.Spec
public import Library.Numerics.Fourier.Bridge.Alias
public import Library.Numerics.Fourier.Fft.Error
public import Library.Numerics.Interval.ArithEncloses
public import Library.Numerics.Polynomial.IntervalProof
public import Library.Numerics.Interval.Cells.Proof
public import Library.Numerics.Reductions.Binary64

@[expose] public section

/-!
The bridge's program against `BridgeSound`.  `bridgeOk_iff` proves the input check equivalent to
`ValidBridge` with the transform's own length lemmas `accepts` and `rejects`.  `massI_encloses` and
`radiusI_encloses` give intervals of the mass and of the radius from the interval library's
enclosures.  For an entry `j`, the transform's error theorem `fft_error` bounds the distance of its
words from the parts of `X_i = Σ_j x_j e^(-2πi j i/N)` at the slot `i = (j - K) mod N`, which equals
`X_k` at `k = j - K` (`slot_angle`); the samples' errors change `X_k / N` by at most `η`; and
`aliasing_error` bounds the distance of the exact samples' transform from `ẑ_k`.  The three
distances add up to at most the radius, by which the program widens the interval.
-/

namespace Library.Numerics.Fourier.Bridge

open Set
open CodeLib.IEEE64 (value Finite)
open Library.Numerics.Bounds Library.Numerics.Interval
open Library.Numerics.Interval.Cells (size_word idx)
open Library.Numerics.Polynomial (encloses_point)
open Library.Numerics.Fourier.Fft (levels fftWith fft accepts rejects abs_value)
open LeanExe.Dialect
open LeanExe.ProofKit.F64Approx (FApprox)

set_option exponentiation.threshold 4096

/-! ### The input check -/

theorem samplesFinite_iff {xs : Array Float} (h : xs.size < 2 ^ 63) :
    samplesFinite xs = true ↔ ∀ v ∈ xs, Finite v.toBits := by
  unfold samplesFinite
  rw [loop_and_iff, size_word h]
  constructor
  · intro hf v hv
    obtain ⟨i, hi, rfl⟩ := Array.mem_iff_getElem.mp hv
    have := hf i hi
    rw [idx (by omega), finite_iff, getElem!_pos xs i hi] at this
    exact this
  · intro hf k hk
    rw [idx (by omega), finite_iff, getElem!_pos xs k hk]
    exact hf _ (Array.getElem_mem hk)

/-- The previous statement of `samplesFinite_iff`, for the alias `allFinite`. -/
theorem allFinite_iff {xs : Array Float} (h : xs.size < 2 ^ 63) :
    allFinite xs = true ↔ ∀ v ∈ xs, Finite v.toBits :=
  samplesFinite_iff h

theorem positive_iff {L : Float} (fL : Finite L.toBits) :
    (0.0 : Float) < L ↔ 0 < value L.toBits := by
  have := lt_iff_value zero_lit_value.1 fL
  rwa [zero_lit_value.2] at this

theorem nonneg_iff {L : Float} (fL : Finite L.toBits) :
    (0.0 : Float) ≤ L ↔ 0 ≤ value L.toBits := by
  have := le_iff_value zero_lit_value.1 fL
  rwa [zero_lit_value.2] at this

theorem half_toNat {xs : Array Float} (h : xs.size < 2 ^ 62) :
    (xs.size.toUInt64 / 2).toNat = xs.size / 2 := by
  rw [UInt64.toNat_div, size_word (by omega)]; rfl

theorem bridgeOk_iff {xs : Array Float} {L : Float} {K : UInt64} {M2 eta : Float}
    (h : xs.size < 2 ^ 62) :
    bridgeOk xs L K M2 eta = true ↔ ValidBridge xs L K M2 eta := by
  have hk : K ≤ xs.size.toUInt64 / 2 / 2 ↔ 2 * K.toNat ≤ xs.size / 2 := by
    rw [UInt64.le_iff_toNat_le, UInt64.toNat_div, half_toNat h]
    simp only [UInt64.reduceToNat]
    omega
  have haf := samplesFinite_iff (xs := xs) (by omega)
  unfold bridgeOk ValidBridge
  simp only [Bool.and_eq_true]
  constructor
  · rintro ⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, hf⟩, fL⟩, pL⟩, fM⟩, pM⟩, fe⟩, pe⟩, hK⟩
    have fL' := (finite_iff L).mp fL
    have fM' := (finite_iff M2).mp fM
    have fe' := (finite_iff eta).mp fe
    refine ⟨?_, haf.mp hf, fL', (positive_iff fL').mp (of_decide_eq_true pL), fM',
      (nonneg_iff fM').mp (of_decide_eq_true pM), fe', (nonneg_iff fe').mp (of_decide_eq_true pe),
      hk.mp (of_decide_eq_true hK)⟩
    by_contra hc
    push Not at hc
    have := rejects xs (by omega) hc
    rw [h1, h2] at this
    exact absurd this (by decide)
  · rintro ⟨⟨m, hm⟩, hf, fL, pL, fM, pM, fe, pe, hK⟩
    have hm62 : m < 62 := by
      by_contra hc
      have : 2 ^ 62 ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    have hl := accepts xs m hm hm62
    simp only [Bool.and_eq_true] at hl
    exact ⟨⟨⟨⟨⟨⟨⟨⟨hl, haf.mpr hf⟩, (finite_iff L).mpr fL⟩,
      decide_eq_true ((positive_iff fL).mpr pL)⟩, (finite_iff M2).mpr fM⟩,
      decide_eq_true ((nonneg_iff fM).mpr pM)⟩, (finite_iff eta).mpr fe⟩,
      decide_eq_true ((nonneg_iff fe).mpr pe)⟩, decide_eq_true (hk.mpr hK)⟩

/-! ### The radius -/

theorem massI_encloses (xs : Array Float) (h : xs.size < 2 ^ 63) :
    Encloses (massI xs) (∑ i ∈ Finset.range xs.size, |value xs[i]!.toBits|) := by
  unfold massI
  have key := loop_induction (n := xs.size.toUInt64) (init := point 0.0)
    (f := fun i acc => add acc (point (Float.abs xs[i.toNat]!)))
    (fun k acc => Encloses acc (∑ i ∈ Finset.range k, |value xs[i]!.toBits|))
    (by
      have := encloses_point (0.0 : Float)
      rwa [zero_lit_value.2] at this)
    (fun k acc hk ih => by
      rw [size_word h] at hk
      rw [Finset.sum_range_succ, idx (by omega)]
      have hp := encloses_point (Float.abs xs[k]!)
      rw [abs_value] at hp
      exact encloses_add ih hp)
  rwa [size_word h] at key

/-- The values of the constants. -/
theorem fftRate_value : Finite fftRate.toBits ∧ value fftRate.toBits = 5 / 2 ^ 49 := by
  have hs : Wasm.IEEE64.scaledValue fftRate.toBits = 5 * 2 ^ 1025 := by
    unfold fftRate; decide +kernel
  refine ⟨by unfold fftRate CodeLib.IEEE64.Finite; decide +kernel, ?_⟩
  simp only [value, hs]
  push_cast
  norm_num

theorem fftTiny_value : Finite fftTiny.toBits ∧ value fftTiny.toBits = 1 / 2 ^ 1000 := by
  have hs : Wasm.IEEE64.scaledValue fftTiny.toBits = 2 ^ 74 := by
    unfold fftTiny; decide +kernel
  refine ⟨by unfold fftTiny CodeLib.IEEE64.Finite; decide +kernel, ?_⟩
  simp only [value, hs]
  push_cast
  norm_num

theorem three_value : Finite (3.0 : Float).toBits ∧ value (3.0 : Float).toBits = 3 := by
  have hb : (3.0 : Float).toBits = 0x4008000000000000 := by decide +kernel
  have hs : Wasm.IEEE64.scaledValue 0x4008000000000000 = 3 * 2 ^ 1074 := by decide +kernel
  refine ⟨by rw [hb]; unfold CodeLib.IEEE64.Finite; decide +kernel, ?_⟩
  simp only [value, hb, hs]
  push_cast
  norm_num

/-- `radiusI` encloses `L L M₂/3/N/N + η + (m (5/2^49) M + 2^-1000)/N` for `N = n ≤ 2^53` and
`m ≤ 2^53`, with `M` the mass of `xs`. -/
theorem radiusI_encloses (xs : Array Float) (h : xs.size < 2 ^ 63) (L M2 eta : Float)
    (n m : UInt64) (hn : n.toNat ≤ 2 ^ 53) (hm : m.toNat ≤ 2 ^ 53) :
    Encloses (radiusI xs L M2 eta n m)
      (value L.toBits * value L.toBits * value M2.toBits / 3 / (n.toNat : ℝ) / (n.toNat : ℝ) +
        value eta.toBits +
        ((m.toNat : ℝ) * (5 / 2 ^ 49) * (∑ i ∈ Finset.range xs.size, |value xs[i]!.toBits|) +
          1 / 2 ^ 1000) / (n.toNat : ℝ)) := by
  obtain ⟨fn, vn⟩ := Library.Numerics.Reductions.Binary64.toFloat_exact n hn
  obtain ⟨fm, vm⟩ := Library.Numerics.Reductions.Binary64.toFloat_exact m hm
  have en : Encloses (point n.toFloat) (n.toNat : ℝ) := by
    have := encloses_point n.toFloat
    rwa [show value n.toFloat.toBits = (n.toNat : ℝ) by
      have := abs_nonpos_iff.mp vn; linarith] at this
  have em : Encloses (point m.toFloat) (m.toNat : ℝ) := by
    have := encloses_point m.toFloat
    rwa [show value m.toFloat.toBits = (m.toNat : ℝ) by
      have := abs_nonpos_iff.mp vm; linarith] at this
  have e3 : Encloses (point 3.0) 3 := by
    have := encloses_point (3.0 : Float); rwa [three_value.2] at this
  have er : Encloses (point fftRate) (5 / 2 ^ 49) := by
    have := encloses_point fftRate; rwa [fftRate_value.2] at this
  have et : Encloses (point fftTiny) (1 / 2 ^ 1000) := by
    have := encloses_point fftTiny; rwa [fftTiny_value.2] at this
  unfold radiusI
  exact encloses_add (encloses_add (encloses_div (encloses_div (encloses_div (encloses_mul
    (encloses_mul (encloses_point L) (encloses_point L)) (encloses_point M2)) e3) en) en)
    (encloses_point eta)) (encloses_div (encloses_add (encloses_mul (encloses_mul em er)
    (massI_encloses xs h)) et) en)

/-! ### The transform of the input -/

open Complex (I)

theorem exp_angle (θ : ℝ) : Complex.exp (-(θ * I)) = ⟨Real.cos θ, -Real.sin θ⟩ := by
  apply Complex.ext
  · rw [← neg_mul, ← Complex.ofReal_neg, Complex.exp_ofReal_mul_I_re, Real.cos_neg]
  · rw [← neg_mul, ← Complex.ofReal_neg, Complex.exp_ofReal_mul_I_im, Real.sin_neg]

/-- The parts of `wordCoeff` as the cosine and sine sums of the transform's theorems. -/
theorem wordCoeff_parts (xs : Array Float) {N : ℕ} (hN : 0 < N) (k : ℤ) :
    (wordCoeff xs N k).re * N = ∑ j ∈ Finset.range N, (value xs[2 * j]!.toBits *
        Real.cos (2 * Real.pi * j * k / N) + value xs[2 * j + 1]!.toBits *
        Real.sin (2 * Real.pi * j * k / N)) ∧
    (wordCoeff xs N k).im * N = ∑ j ∈ Finset.range N, (value xs[2 * j + 1]!.toBits *
        Real.cos (2 * Real.pi * j * k / N) - value xs[2 * j]!.toBits *
        Real.sin (2 * Real.pi * j * k / N)) := by
  have hN' : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  have he : ∀ j : ℕ, Complex.exp (-(2 * Real.pi * I * j * k / N)) =
      ⟨Real.cos (2 * Real.pi * j * k / N), -Real.sin (2 * Real.pi * j * k / N)⟩ := by
    intro j
    rw [← exp_angle]
    congr 2
    push_cast
    ring
  have hsum : ∑ j ∈ Finset.range N, sample xs j * Complex.exp (-(2 * Real.pi * I * j * k / N)) =
      ⟨∑ j ∈ Finset.range N, (value xs[2 * j]!.toBits * Real.cos (2 * Real.pi * j * k / N) +
        value xs[2 * j + 1]!.toBits * Real.sin (2 * Real.pi * j * k / N)),
       ∑ j ∈ Finset.range N, (value xs[2 * j + 1]!.toBits * Real.cos (2 * Real.pi * j * k / N) -
        value xs[2 * j]!.toBits * Real.sin (2 * Real.pi * j * k / N))⟩ := by
    apply Complex.ext
    · rw [Complex.re_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [he]; simp [sample]
    · rw [Complex.im_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [he]; simp [sample]; ring
  unfold wordCoeff
  rw [hsum]
  have hc : (1 / N : ℂ) = ((1 / N : ℝ) : ℂ) := by push_cast; rfl
  rw [hc, Complex.re_ofReal_mul, Complex.im_ofReal_mul]
  constructor <;> rw [mul_comm, ← mul_assoc, mul_one_div_cancel hN', one_mul]

/-- The input's transform lies within `η` of the transform of the exact samples. -/
theorem wordCoeff_near {xs : Array Float} {L eta : Float} {z : ℝ → ℂ} (hs : SamplesNear xs L eta z)
    (hN : 0 < xs.size / 2) (k : ℤ) :
    ‖wordCoeff xs (xs.size / 2) k - sampledCoeff (value L.toBits) (xs.size / 2) z k‖ ≤
      value eta.toBits := by
  set N := xs.size / 2 with hNdef
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  unfold wordCoeff sampledCoeff
  rw [← mul_sub, ← Finset.sum_sub_distrib, norm_mul]
  have hb : ‖∑ j ∈ Finset.range N, (sample xs j * Complex.exp (-(2 * Real.pi * I * j * k / N)) -
      z (j * value L.toBits / N) * Complex.exp (-(2 * Real.pi * I * j * k / N)))‖ ≤
      N * value eta.toBits := by
    refine (norm_sum_le _ _).trans ?_
    calc ∑ j ∈ Finset.range N, ‖sample xs j * Complex.exp (-(2 * Real.pi * I * j * k / N)) -
          z (j * value L.toBits / N) * Complex.exp (-(2 * Real.pi * I * j * k / N))‖
        ≤ ∑ _j ∈ Finset.range N, value eta.toBits := Finset.sum_le_sum fun j hj => by
          rw [← sub_mul, norm_mul]
          have h1 : ‖Complex.exp (-(2 * Real.pi * I * j * k / N))‖ = 1 := by
            rw [Complex.norm_exp]
            have : (-(2 * (Real.pi : ℂ) * I * j * k / N)).re = 0 := by simp [Complex.div_re]
            rw [this, Real.exp_zero]
          rw [h1, mul_one]
          exact hs j (Finset.mem_range.mp hj)
      _ = N * value eta.toBits := by simp
  have h1 : ‖(1 / N : ℂ)‖ = 1 / N := by
    rw [norm_div, norm_one, Complex.norm_natCast]
  rw [h1]
  calc 1 / (N : ℝ) * ‖_‖ ≤ 1 / N * (N * value eta.toBits) := by gcongr
    _ = value eta.toBits := by field_simp

/-- The cosine and sine of `2π j i / N` at a slot `i = k + N q` are those at the frequency `k`. -/
theorem slot_angle {N : ℕ} {i : ℕ} {k q : ℤ} (hN : 0 < N) (hi : (i : ℤ) = k + N * q) (j : ℕ) :
    Real.cos (2 * Real.pi * j * i / N) = Real.cos (2 * Real.pi * j * k / N) ∧
      Real.sin (2 * Real.pi * j * i / N) = Real.sin (2 * Real.pi * j * k / N) := by
  have hN' : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  have hir : (i : ℝ) = k + N * q := by exact_mod_cast hi
  have e : 2 * Real.pi * j * i / N =
      2 * Real.pi * j * k / N + ((j * q : ℤ) : ℝ) * (2 * Real.pi) := by
    rw [hir]; push_cast; field_simp
  rw [e]
  exact ⟨Real.cos_add_int_mul_two_pi _ _, Real.sin_add_int_mul_two_pi _ _⟩

/-- The mass of the transform's theorems is the sum of the magnitudes of the floats. -/
theorem mass_pairs (xs : Array Float) (N : ℕ) :
    ∑ j ∈ Finset.range N, (|value xs[2 * j]!.toBits| + |value xs[2 * j + 1]!.toBits|) =
      ∑ i ∈ Finset.range (2 * N), |value xs[i]!.toBits| := by
  induction N with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, show 2 * (n + 1) = 2 * n + 1 + 1 by ring,
      Finset.sum_range_succ, Finset.sum_range_succ]
    ring

/-! ### An entry -/

/-- A word within `E` of the transform's part at a slot `i ≡ k (mod 2^m)`, divided by `2^m`, lies
within `E/2^m` of the part of `X_k/N`. -/
theorem slot_word {xs : Array Float} {m : ℕ} {k : ℤ} {i : ℕ} {q : ℤ}
    (hi : (i : ℤ) = k + 2 ^ m * q) {yre yim E : ℝ}
    (hre : |yre - ∑ j ∈ Finset.range (2 ^ m), (value xs[2 * j]!.toBits *
        Real.cos (2 * Real.pi * j * i / 2 ^ m) + value xs[2 * j + 1]!.toBits *
        Real.sin (2 * Real.pi * j * i / 2 ^ m))| ≤ E)
    (him : |yim - ∑ j ∈ Finset.range (2 ^ m), (value xs[2 * j + 1]!.toBits *
        Real.cos (2 * Real.pi * j * i / 2 ^ m) - value xs[2 * j]!.toBits *
        Real.sin (2 * Real.pi * j * i / 2 ^ m))| ≤ E) :
    |(wordCoeff xs (2 ^ m) k).re - yre / 2 ^ m| ≤ E / 2 ^ m ∧
      |(wordCoeff xs (2 ^ m) k).im - yim / 2 ^ m| ≤ E / 2 ^ m := by
  have hN0 : 0 < 2 ^ m := by positivity
  have hNpos : (0 : ℝ) < 2 ^ m := by positivity
  obtain ⟨pre, pim⟩ := wordCoeff_parts xs hN0 k
  have hS : ∀ j : ℕ, Real.cos (2 * Real.pi * j * i / 2 ^ m) =
        Real.cos (2 * Real.pi * j * k / 2 ^ m) ∧
      Real.sin (2 * Real.pi * j * i / 2 ^ m) = Real.sin (2 * Real.pi * j * k / 2 ^ m) := by
    intro j
    have := slot_angle (N := 2 ^ m) hN0 (i := i) (k := k) (q := q) (by push_cast; exact hi) j
    simpa only [Nat.cast_pow, Nat.cast_ofNat] using this
  simp only [Nat.cast_pow, Nat.cast_ofNat] at pre pim
  have sre : ∑ j ∈ Finset.range (2 ^ m), (value xs[2 * j]!.toBits *
      Real.cos (2 * Real.pi * j * i / 2 ^ m) + value xs[2 * j + 1]!.toBits *
      Real.sin (2 * Real.pi * j * i / 2 ^ m)) = (wordCoeff xs (2 ^ m) k).re * 2 ^ m := by
    rw [pre]
    exact Finset.sum_congr rfl fun j _ => by rw [(hS j).1, (hS j).2]
  have sim : ∑ j ∈ Finset.range (2 ^ m), (value xs[2 * j + 1]!.toBits *
      Real.cos (2 * Real.pi * j * i / 2 ^ m) - value xs[2 * j]!.toBits *
      Real.sin (2 * Real.pi * j * i / 2 ^ m)) = (wordCoeff xs (2 ^ m) k).im * 2 ^ m := by
    rw [pim]
    exact Finset.sum_congr rfl fun j _ => by rw [(hS j).1, (hS j).2]
  rw [sre] at hre
  rw [sim] at him
  have hw : ∀ a y : ℝ, |y - a * 2 ^ m| ≤ E → |a - y / 2 ^ m| ≤ E / 2 ^ m := by
    intro a y h
    have e : a - y / 2 ^ m = -(y - a * 2 ^ m) / 2 ^ m := by field_simp; ring
    rw [e, abs_div, abs_neg, abs_of_pos hNpos]
    exact div_le_div_of_nonneg_right h hNpos.le
  exact ⟨hw _ _ hre, hw _ _ him⟩

/-- The distance of a coefficient from the word of the transform at a slot `i ≡ k (mod 2^m)`,
divided by `2^m`, when the word lies within `E` of the transform's part. -/
theorem coeff_near {xs : Array Float} {L M2 eta : Float} {m : ℕ} (hsz : xs.size = 2 * 2 ^ m)
    {z : ℝ → ℂ} (hz : Admissible (value L.toBits) (value M2.toBits) z) (hL : 0 < value L.toBits)
    (hs : SamplesNear xs L eta z) {k : ℤ} (hk : 2 * |k| ≤ 2 ^ m) {i : ℕ} {q : ℤ}
    (hi : (i : ℤ) = k + 2 ^ m * q) {yre yim E : ℝ}
    (hre : |yre - ∑ j ∈ Finset.range (2 ^ m), (value xs[2 * j]!.toBits *
        Real.cos (2 * Real.pi * j * i / 2 ^ m) + value xs[2 * j + 1]!.toBits *
        Real.sin (2 * Real.pi * j * i / 2 ^ m))| ≤ E)
    (him : |yim - ∑ j ∈ Finset.range (2 ^ m), (value xs[2 * j + 1]!.toBits *
        Real.cos (2 * Real.pi * j * i / 2 ^ m) - value xs[2 * j]!.toBits *
        Real.sin (2 * Real.pi * j * i / 2 ^ m))| ≤ E) :
    |(coeffC (value L.toBits) z k).re - yre / 2 ^ m| ≤
        value L.toBits ^ 2 * value M2.toBits / (3 * (2 ^ m) ^ 2) + value eta.toBits + E / 2 ^ m ∧
      |(coeffC (value L.toBits) z k).im - yim / 2 ^ m| ≤
        value L.toBits ^ 2 * value M2.toBits / (3 * (2 ^ m) ^ 2) + value eta.toBits +
          E / 2 ^ m := by
  have hN : xs.size / 2 = 2 ^ m := by omega
  have hN0 : 0 < 2 ^ m := by positivity
  have halias := aliasing_error (N := 2 ^ m) hL hz hN0 (by exact_mod_cast hk)
  have hnear := wordCoeff_near hs (by omega) k
  rw [hN] at hnear
  simp only [Nat.cast_pow, Nat.cast_ofNat] at halias
  obtain ⟨h1, h2⟩ := slot_word hi hre him
  set X := wordCoeff xs (2 ^ m) k
  set S := sampledCoeff (value L.toBits) (2 ^ m) z k
  set C := coeffC (value L.toBits) z k
  have hXS : |S.re - X.re| ≤ value eta.toBits ∧ |S.im - X.im| ≤ value eta.toBits := by
    rw [abs_sub_comm S.re, abs_sub_comm S.im, ← Complex.sub_re, ← Complex.sub_im]
    exact ⟨(Complex.abs_re_le_norm _).trans hnear, (Complex.abs_im_le_norm _).trans hnear⟩
  have hCS : |C.re - S.re| ≤ value L.toBits ^ 2 * value M2.toBits / (3 * (2 ^ m) ^ 2) ∧
      |C.im - S.im| ≤ value L.toBits ^ 2 * value M2.toBits / (3 * (2 ^ m) ^ 2) := by
    rw [abs_sub_comm C.re, abs_sub_comm C.im, ← Complex.sub_re, ← Complex.sub_im]
    exact ⟨(Complex.abs_re_le_norm _).trans halias, (Complex.abs_im_le_norm _).trans halias⟩
  constructor
  · have := abs_sub_le C.re S.re (yre / 2 ^ m)
    have := abs_sub_le S.re X.re (yre / 2 ^ m)
    linarith [hXS.1, hCS.1]
  · have := abs_sub_le C.im S.im (yim / 2 ^ m)
    have := abs_sub_le S.im X.im (yim / 2 ^ m)
    linarith [hXS.2, hCS.2]

theorem around_encloses {R : Interval} {r t : ℝ} (hR : Encloses R r) (hs : R.status = 0)
    (ht : |t| ≤ r) : Encloses (around R.hi) t := by
  obtain ⟨_, _, fh, _, hrh⟩ := hR hs
  intro h
  unfold around at h ⊢
  obtain ⟨_, _, _, hc⟩ := make_sound h
  refine hc t ?_ ?_
  · rw [(neg_value fh).2]; linarith [neg_abs_le t]
  · linarith [le_abs_self t]

/-- An accepted entry contains every value within the radius of the word divided by `N`. -/
theorem entry_contains {R : Interval} {r : ℝ} (hR : Encloses R r) (hs : R.status = 0)
    {w n : Float} {N : ℝ} (hn : Encloses (point n) N) {x : ℝ} (hx : |x - value w.toBits / N| ≤ r)
    (h0 : (add (div (point w) (point n)) (around R.hi)).status = 0) :
    Contains ⟨0, (add (div (point w) (point n)) (around R.hi)).lo,
      (add (div (point w) (point n)) (around R.hi)).hi⟩ x := by
  have he := encloses_add (encloses_div (encloses_point w) hn) (around_encloses hR hs hx)
  rw [add_sub_cancel] at he
  exact ⟨rfl, (he h0).2⟩

/-- The slot of entry `j`: below `n`, with `slot ≡ j - K (mod n)`. -/
theorem slot_spec {n K : UInt64} {j : ℕ} (hn : n.toNat < 2 ^ 62) (hn0 : 0 < n.toNat)
    (hK : 2 * K.toNat ≤ n.toNat) (hj : j < 2 * K.toNat + 1) :
    (slot n K (UInt64.ofNat j)).toNat < n.toNat ∧
      (2 * slot n K (UInt64.ofNat j)).toNat = 2 * (slot n K (UInt64.ofNat j)).toNat ∧
      (2 * slot n K (UInt64.ofNat j) + 1).toNat = 2 * (slot n K (UInt64.ofNat j)).toNat + 1 ∧
      ∃ q : ℤ, ((slot n K (UInt64.ofNat j)).toNat : ℤ) = ((j : ℤ) - K.toNat) + n.toNat * q := by
  have hj' : (UInt64.ofNat j).toNat = j := Library.Numerics.Fourier.Fft.toNat_ofNat_lt (by omega)
  have hi : (slot n K (UInt64.ofNat j)).toNat < n.toNat ∧
      ∃ q : ℤ, ((slot n K (UInt64.ofNat j)).toNat : ℤ) = ((j : ℤ) - K.toNat) + n.toNat * q := by
    unfold slot
    split
    · rename_i hlt
      rw [UInt64.lt_iff_toNat_lt, hj'] at hlt
      have e : (n - K + UInt64.ofNat j).toNat = n.toNat - K.toNat + j := by
        rw [UInt64.toNat_add, UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega)),
          hj']
        exact Nat.mod_eq_of_lt (by omega)
      rw [e]
      exact ⟨by omega, 1, by omega⟩
    · rename_i hlt
      rw [UInt64.lt_iff_toNat_lt, hj'] at hlt
      have e : (UInt64.ofNat j - K).toNat = j - K.toNat := by
        rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega)), hj']
      rw [e]
      exact ⟨by omega, 0, by omega⟩
  refine ⟨hi.1, ?_, ?_, hi.2⟩
  · rw [UInt64.toNat_mul]; simp only [UInt64.reduceToNat]; omega
  · rw [UInt64.toNat_add, UInt64.toNat_mul]; simp only [UInt64.reduceToNat]; omega

/-! ### The program against `BridgeSound` -/

theorem tiny_le {m : ℕ} (hm : m ≤ 72) : (2 : ℝ) ^ m / 2 ^ 1072 ≤ 1 / 2 ^ 1000 := by
  rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]
  calc (2 : ℝ) ^ m * 2 ^ 1000 ≤ 2 ^ 72 * 2 ^ 1000 :=
        mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hm) (by positivity)
    _ = 2 ^ 1072 := by norm_num

/-- `fftCoeffs` meets `BridgeSound` on arrays of fewer than `2^30` floats. -/
theorem fftCoeffs_sound (xs : Array Float) (L : Float) (K : UInt64) (M2 eta : Float)
    (h : xs.size < 2 ^ 30) : BridgeSound xs L K M2 eta (fftCoeffs xs L K M2 eta) := by
  have hrej : ValidBridge xs L K M2 eta →
      BridgeSound xs L K M2 eta ⟨1, #[], #[], #[], #[]⟩ := fun hv =>
    ⟨Or.inr (Or.inl rfl), ⟨fun h1 => absurd h1 (by decide), fun hn => absurd hv hn⟩,
      fun _ => ⟨rfl, rfl, rfl, rfl⟩, fun h0 => absurd h0 (by decide)⟩
  unfold fftCoeffs fftCoeffsWith
  by_cases hok : bridgeOk xs L K M2 eta = true
  swap
  · have hv : ¬ValidBridge xs L K M2 eta := fun hv => hok ((bridgeOk_iff (by omega)).mpr hv)
    simp only [hok, Bool.false_eq_true, ↓reduceIte]
    exact ⟨Or.inr (Or.inr rfl), ⟨fun _ => hv, fun _ => rfl⟩, fun _ => ⟨rfl, rfl, rfl, rfl⟩,
      fun h0 => absurd h0 (by decide)⟩
  have hv := (bridgeOk_iff (by omega)).mp hok
  simp only [hok, ↓reduceIte]
  have hnN := half_toNat (xs := xs) (by omega)
  generalize xs.size.toUInt64 / 2 = n at hnN ⊢
  generalize hy : fftWith Library.Numerics.Float64.Trig.invPi
    Library.Numerics.Float64.Trig.halfPi xs = y
  generalize hR : radiusI xs L M2 eta n (levels n) = R
  split
  swap
  · exact hrej hv
  rename_i hc
  simp only [Bool.and_eq_true, beq_iff_eq] at hc
  obtain ⟨hys, hRs⟩ := hc
  obtain ⟨⟨m, hm⟩, hf, fL, pL, fM, pM, fe, pe, hK⟩ := hv
  have hm28 : m ≤ 28 := by
    by_contra hc
    have : 2 ^ 29 ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  have hp : 2 ^ m ≤ 2 ^ 28 := Nat.pow_le_pow_right (by norm_num) hm28
  have hn2 : n.toNat = 2 ^ m := by omega
  have hnE : n = UInt64.ofNat (2 ^ m) :=
    UInt64.toNat_inj.mp (by rw [hn2, Library.Numerics.Fourier.Fft.toNat_ofNat_lt (by omega)])
  have hlev : (levels n).toNat = m := by
    rw [hnE, Library.Numerics.Fourier.Fft.levels_pow m (by omega),
      Library.Numerics.Fourier.Fft.toNat_ofNat_lt (by omega)]
  have hc : (2 * K + 1).toNat = 2 * K.toNat + 1 := by
    rw [UInt64.toNat_add, UInt64.toNat_mul]; simp only [UInt64.reduceToNat]; omega
  have hne : fft xs ≠ #[] := by
    intro h0
    have h0' : y = #[] := by rw [← hy]; exact h0
    rw [h0'] at hys
    have h1 : ((2 : UInt64) * n).toNat = 0 := by rw [← hys]; rfl
    rw [UInt64.toNat_mul, hn2] at h1
    simp only [UInt64.reduceToNat] at h1
    have hP : 0 < 2 ^ m := by positivity
    generalize 2 ^ m = P at h1 hP hp
    omega
  obtain ⟨m', hm', -, -, hsize, hk⟩ := Library.Numerics.Fourier.Fft.fft_error xs (by omega) hne
  have hmm : m' = m := Nat.pow_right_injective le_rfl (by show 2 ^ m' = 2 ^ m; omega)
  subst hmm
  have hyf : fft xs = y := hy
  rw [hyf] at hsize hk
  have hRe := radiusI_encloses xs (by omega) L M2 eta n (levels n) (by omega) (by omega)
  rw [hR, hn2, hlev] at hRe
  have hMass : ∑ j ∈ Finset.range (2 ^ m'),
      (|value xs[2 * j]!.toBits| + |value xs[2 * j + 1]!.toBits|) =
      ∑ i ∈ Finset.range xs.size, |value xs[i]!.toBits| := by
    rw [mass_pairs, hm]
  have en : Encloses (point n.toFloat) ((2 : ℝ) ^ m') := by
    obtain ⟨_, vn⟩ := Library.Numerics.Reductions.Binary64.toFloat_exact n (by omega)
    have := encloses_point n.toFloat
    rwa [show value n.toFloat.toBits = (2 : ℝ) ^ m' by
      have := abs_nonpos_iff.mp vn; rw [hn2] at this; push_cast at this; linarith] at this
  set r := value L.toBits * value L.toBits * value M2.toBits / 3 / ((2 ^ m' : ℕ) : ℝ) /
      ((2 ^ m' : ℕ) : ℝ) + value eta.toBits +
      ((m' : ℝ) * (5 / 2 ^ 49) * (∑ i ∈ Finset.range xs.size, |value xs[i]!.toBits|) +
        1 / 2 ^ 1000) / ((2 ^ m' : ℕ) : ℝ) with hr
  have hr0 : 0 ≤ r := by
    have : 0 ≤ ∑ i ∈ Finset.range xs.size, |value xs[i]!.toBits| :=
      Finset.sum_nonneg fun _ _ => abs_nonneg _
    positivity
  have hEr : ∀ x yv : ℝ, |x - yv / 2 ^ m'| ≤ value L.toBits ^ 2 * value M2.toBits /
      (3 * (2 ^ m') ^ 2) + value eta.toBits + (m' * (5 / 2 ^ 49) * ∑ j ∈ Finset.range (2 ^ m'),
        (|value xs[2 * j]!.toBits| + |value xs[2 * j + 1]!.toBits|) + 2 ^ m' / 2 ^ 1072) / 2 ^ m' →
      |x - yv / 2 ^ m'| ≤ r := by
    intro x yv hx
    refine hx.trans ?_
    rw [hr, hMass]
    push_cast
    have ht := tiny_le (m := m') (by omega)
    have hpos : (0 : ℝ) < 2 ^ m' := by positivity
    have e : value L.toBits ^ 2 * value M2.toBits / (3 * (2 ^ m') ^ 2) =
        value L.toBits * value L.toBits * value M2.toBits / 3 / 2 ^ m' / 2 ^ m' := by ring
    rw [e]
    gcongr
  have hv : ValidBridge xs L K M2 eta := ⟨⟨m', hm⟩, hf, fL, pL, fM, pM, fe, pe, hK⟩
  split
  swap
  · exact hrej hv
  rename_i hloop
  rw [loop_and_iff, hc] at hloop
  have hP : 0 < 2 ^ m' := by positivity
  refine ⟨Or.inl rfl, ⟨fun h3 => absurd (show (0 : UInt64) = 3 from h3) (by decide),
    fun hn => absurd hv hn⟩, fun h0 => absurd rfl h0, fun _ => ⟨hv, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  any_goals rw [build_size, hc]
  · intro j hj
    obtain ⟨hi, h2i, h2i1, -⟩ := slot_spec (n := n) (K := K) (j := j) (by omega) (by omega)
      (by omega) hj
    have hj' : (UInt64.ofNat j).toNat = j := Library.Numerics.Fourier.Fft.toNat_ofNat_lt (by omega)
    have hjc : j < (2 * K + 1).toNat := by omega
    have hst := hloop j hj
    simp only [build_get hjc, hj', h2i, h2i1, Bool.and_eq_true, beq_iff_eq] at hst ⊢
    have h0 : |0| ≤ r := by rw [abs_zero]; exact hr0
    exact ⟨⟨_, entry_contains hRe hRs en (by rw [sub_self]; exact h0) hst.1⟩,
      ⟨_, entry_contains hRe hRs en (by rw [sub_self]; exact h0) hst.2⟩⟩
  · intro z hz hs j hj
    obtain ⟨hi, h2i, h2i1, q, hq⟩ := slot_spec (n := n) (K := K) (j := j) (by omega) (by omega)
      (by omega) hj
    have hj' : (UInt64.ofNat j).toNat = j := Library.Numerics.Fourier.Fft.toNat_ofNat_lt (by omega)
    have hjc : j < (2 * K + 1).toNat := by omega
    have hst := hloop j hj
    simp only [build_get hjc, hj', h2i, h2i1, Bool.and_eq_true, beq_iff_eq] at hst ⊢
    have hk2 : 2 * |(j : ℤ) - K.toNat| ≤ 2 ^ m' := by
      have hK' : 2 * K.toNat ≤ 2 ^ m' := by omega
      have h1 : |(j : ℤ) - K.toNat| ≤ K.toNat := abs_le.mpr ⟨by omega, by omega⟩
      have h2 : (2 * K.toNat : ℤ) ≤ 2 ^ m' := by exact_mod_cast hK'
      linarith
    obtain ⟨⟨-, hre⟩, ⟨-, him⟩⟩ := hk (slot n K (UInt64.ofNat j)).toNat (by omega)
    obtain ⟨c1, c2⟩ := coeff_near hm' hz pL hs hk2 (q := q) (by rw [hq, hn2]; push_cast; ring)
      hre him
    exact ⟨entry_contains hRe hRs en (hEr _ _ c1) hst.1,
      entry_contains hRe hRs en (hEr _ _ c2) hst.2⟩

end Library.Numerics.Fourier.Bridge
