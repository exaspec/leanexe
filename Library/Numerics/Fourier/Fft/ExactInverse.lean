module

public import Library.Numerics.Fourier.Fft.Exact

@[expose] public section

/-!
The inverse of the exact transform.  In a field in which `-1 ≠ 1`, an element `ω` with
`ω ^ (2 ^ (m - 1)) = -1` has order `2 ^ m` (`orderOf_root`), so `Σ_(k<n) ω ^ (k e)` is `n` when
`n ∣ e` and 0 otherwise, `n = 2 ^ m` (`sum_pow_order`), and the transform with `ω⁻¹` undoes the
transform with `ω` up to the factor `n` (`dftRing_inversion`).

Over `ℂ`, `idft m X k = (1 / 2 ^ m) Σ_(j < 2 ^ m) X j e ^ (2 π i j k / 2 ^ m)` is the inverse
transform with the positive sign and the factor `1 / n` of the Fourier family's `inverse`, and
`ifft m X` divides by `2 ^ m` the radix-2 algorithm of `Exact.radix2` with the table
`itwiddle m t = e ^ (2 π i t / 2 ^ m)`.  `ifft_eq_idft` states that the two agree, `idft_dft` and
`dft_idft` that the transforms invert each other at every position below `2 ^ m`, and `ifft_fft` and
`fft_ifft` the same for the radix-2 algorithms.  `idft_re` and `idft_im` write the parts of
`idft m X k` as the sums of the family's `inverse_master`.
-/

namespace Library.Numerics.Fourier.Fft.Exact

open Finset

/-! ### Inversion in a field -/

section Field

variable {F : Type*} [Field F]

/-- An element whose `2 ^ (m - 1)`-th power is `-1 ≠ 1` has order `2 ^ m`. -/
theorem orderOf_root (hF : (-1 : F) ≠ 1) (ω : F) (m : ℕ) (hm : 0 < m)
    (hω : ω ^ 2 ^ (m - 1) = -1) : orderOf ω = 2 ^ m := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  rw [Nat.add_sub_cancel] at hω
  exact orderOf_eq_prime_pow (by rw [hω]; exact hF) (by rw [pow_succ, pow_mul, hω]; norm_num)

/-- `Σ_(k<n) ω ^ (k e)` for `ω` of order `n`. -/
theorem sum_pow_order (ω : F) (n : ℕ) (hn : orderOf ω = n) (e : ℕ) :
    ∑ k ∈ range n, ω ^ (k * e) = if n ∣ e then (n : F) else 0 := by
  have hk : ∀ k, ω ^ (k * e) = (ω ^ e) ^ k := fun k => by rw [← pow_mul, mul_comm]
  simp_rw [hk]
  split_ifs with h
  · have : ω ^ e = 1 := by rw [← orderOf_dvd_iff_pow_eq_one, hn]; exact h
    simp [this]
  · have h1 : ω ^ e ≠ 1 := fun h' => h (by rw [← hn]; exact orderOf_dvd_iff_pow_eq_one.mpr h')
    have h2 : (ω ^ e) ^ n = 1 := by
      rw [← pow_mul, mul_comm, pow_mul, ← hn, pow_orderOf_eq_one, one_pow]
    rw [geom_sum_eq h1, h2, sub_self, zero_div]

/-- For `j, l < n`, `n` divides `j + (n - 1) l` exactly when `j = l`. -/
theorem dvd_iff_eq (n j l : ℕ) (hj : j < n) (hl : l < n) : n ∣ j + (n - 1) * l ↔ j = l := by
  constructor
  · intro h
    have h' : (n : ℤ) ∣ (j : ℤ) - l := by
      have e : ((j + (n - 1) * l : ℕ) : ℤ) = ((j : ℤ) - l) + n * l := by
        push_cast [Nat.cast_sub (show 1 ≤ n by omega)]
        ring
      have h2 : (n : ℤ) ∣ ((j + (n - 1) * l : ℕ) : ℤ) := Int.natCast_dvd_natCast.mpr h
      rw [e] at h2
      exact (dvd_add_left (dvd_mul_right _ _)).mp h2
    have := Int.eq_zero_of_abs_lt_dvd h' (by rw [abs_lt]; constructor <;> omega)
    omega
  · rintro rfl
    refine ⟨j, ?_⟩
    have : j ≤ n * j := Nat.le_mul_of_pos_left j (by omega)
    rw [Nat.sub_mul, one_mul]
    omega

theorem dftRing_inversion_of_order {n : ℕ} {ω ω' : F}
    (hn : orderOf ω = n) (hωω' : ω * ω' = 1) (x : ℕ → F) {l : ℕ} (hl : l < n) :
    dftRing ω' n (dftRing ω n x) l = n * x l := by
  have hpow : ω ^ n = 1 := by rw [← hn]; exact pow_orderOf_eq_one ω
  have hω' : ω' = ω ^ (n - 1) := by
    have h0 : ω ≠ 0 := left_ne_zero_of_mul_eq_one hωω'
    apply mul_left_cancel₀ h0
    rw [hωω', ← pow_succ', Nat.sub_add_cancel (show 1 ≤ n by omega), hpow]
  unfold dftRing
  simp_rw [sum_mul]
  rw [sum_comm]
  have inner : ∀ j ∈ range n, ∑ k ∈ range n, x j * ω ^ (j * k) * ω' ^ (k * l) =
      x j * (if j = l then (n : F) else 0) := by
    intro j hj
    have hj' := mem_range.mp hj
    have e : ∀ k, x j * ω ^ (j * k) * ω' ^ (k * l) = x j * ω ^ (k * (j + (n - 1) * l)) := by
      intro k
      rw [hω', ← pow_mul, mul_assoc, ← pow_add]
      congr 2
      ring
    rw [sum_congr rfl fun k _ => e k, ← mul_sum, sum_pow_order ω _ hn,
      if_congr (dvd_iff_eq _ j l hj' hl) rfl rfl]
  rw [sum_congr rfl inner]
  simp only [mul_ite, mul_zero]
  rw [sum_ite_eq' (range n) l, ite_eq_left (mem_range.mpr hl)]
  ring

theorem dftRing_div (ω : F) (n : ℕ) (x : ℕ → F) (c : F) (k : ℕ) :
    dftRing ω n (fun j => x j / c) k = dftRing ω n x k / c := by
  rw [dftRing, dftRing, div_eq_mul_inv, sum_mul]
  refine sum_congr rfl fun j _ => ?_
  ring

/-- The transform with `ω'`, `ω ω' = 1`, of the transform with `ω` is `2 ^ m` times the signal at
every position below `2 ^ m`, when `ω ^ (2 ^ (m - 1)) = -1 ≠ 1` for `m > 0`. -/
theorem dftRing_inversion (hF : (-1 : F) ≠ 1) (ω ω' : F) (hωω' : ω * ω' = 1) (m : ℕ)
    (hω : 0 < m → ω ^ 2 ^ (m - 1) = -1) (x : ℕ → F) (l : ℕ) (hl : l < 2 ^ m) :
    dftRing ω' (2 ^ m) (dftRing ω (2 ^ m) x) l = 2 ^ m * x l := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · have hl0 : l = 0 := by simpa using hl
    subst hl0
    simp [dftRing]
  have hn := orderOf_root hF ω m hm (hω hm)
  simpa only [Nat.cast_pow, Nat.cast_ofNat] using dftRing_inversion_of_order hn hωω' x hl

end Field

/-! ### The complex inverse -/

/-- The factor `e ^ (2 π i t / 2 ^ m)`. -/
noncomputable def itwiddle (m t : ℕ) : ℂ := Complex.exp (2 * Real.pi * Complex.I * t / 2 ^ m)

/-- The radix-2 algorithm with the table `itwiddle m`, divided by `2 ^ m`. -/
noncomputable def ifft (m : ℕ) (X : ℕ → ℂ) (k : ℕ) : ℂ := radix2 (itwiddle m) m X k / 2 ^ m

/-- The inverse transform `(1 / 2 ^ m) Σ_(j < 2 ^ m) X j e ^ (2 π i j k / 2 ^ m)`. -/
noncomputable def idft (m : ℕ) (X : ℕ → ℂ) (k : ℕ) : ℂ :=
  (∑ j ∈ range (2 ^ m), X j * Complex.exp (2 * Real.pi * Complex.I * j * k / 2 ^ m)) / 2 ^ m

theorem itwiddle_pow (m t : ℕ) : itwiddle m 1 ^ t = itwiddle m t := by
  rw [itwiddle, itwiddle, ← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

theorem itwiddle_half (m : ℕ) (hm : 0 < m) : itwiddle m 1 ^ 2 ^ (m - 1) = -1 := by
  obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  rw [itwiddle_pow, itwiddle, Nat.add_sub_cancel,
    show 2 * (Real.pi : ℂ) * Complex.I * ((2 ^ m : ℕ) : ℂ) / 2 ^ (m + 1) = Real.pi * Complex.I by
      push_cast
      field_simp
      ring,
    Complex.exp_pi_mul_I]

theorem twiddle_mul_itwiddle (m : ℕ) : twiddle m 1 * itwiddle m 1 = 1 := by
  rw [twiddle, itwiddle, ← Complex.exp_add,
    show -2 * (Real.pi : ℂ) * Complex.I * ((1 : ℕ) : ℂ) / 2 ^ m +
      2 * Real.pi * Complex.I * ((1 : ℕ) : ℂ) / 2 ^ m = 0 by ring,
    Complex.exp_zero]

theorem dft_eq_dftRing (m : ℕ) (x : ℕ → ℂ) (k : ℕ) :
    dft m x k = dftRing (twiddle m 1) (2 ^ m) x k := by
  rw [dft, dftRing]
  refine sum_congr rfl fun j _ => ?_
  rw [twiddle_pow, twiddle]
  congr 2
  push_cast
  ring

theorem idft_eq_dftRing (m : ℕ) (X : ℕ → ℂ) (k : ℕ) :
    idft m X k = dftRing (itwiddle m 1) (2 ^ m) X k / 2 ^ m := by
  rw [idft, dftRing]
  congr 1
  refine sum_congr rfl fun j _ => ?_
  rw [itwiddle_pow, itwiddle]
  congr 2
  push_cast
  ring

/-- The radix-2 algorithm with the table `e ^ (2 π i t / 2 ^ m)`, divided by `2 ^ m`, equals the
inverse transform at every position below `2 ^ m`. -/
theorem ifft_eq_idft (m : ℕ) (X : ℕ → ℂ) (k : ℕ) (hk : k < 2 ^ m) : ifft m X k = idft m X k := by
  rw [ifft, radix2_eq_dftRing (itwiddle m 1) (itwiddle m) m X (fun t _ => (itwiddle_pow m t).symm)
    (itwiddle_half m) k hk, idft_eq_dftRing]

theorem idft_congr (m : ℕ) (X Y : ℕ → ℂ) (h : ∀ j < 2 ^ m, X j = Y j) (k : ℕ) :
    idft m X k = idft m Y k := by
  rw [idft, idft, sum_congr rfl fun j hj => by rw [h j (mem_range.mp hj)]]

theorem dft_congr (m : ℕ) (x y : ℕ → ℂ) (h : ∀ j < 2 ^ m, x j = y j) (k : ℕ) :
    dft m x k = dft m y k := by
  rw [dft, dft, sum_congr rfl fun j hj => by rw [h j (mem_range.mp hj)]]

/-- The inverse transform undoes the transform at every position below `2 ^ m`. -/
theorem idft_dft (m : ℕ) (x : ℕ → ℂ) (k : ℕ) (hk : k < 2 ^ m) : idft m (dft m x) k = x k := by
  have hx : dft m x = dftRing (twiddle m 1) (2 ^ m) x := funext (dft_eq_dftRing m x)
  rw [idft_eq_dftRing, hx, dftRing_inversion (by norm_num) (twiddle m 1) (itwiddle m 1)
    (twiddle_mul_itwiddle m) m (twiddle_half m) x k hk]
  field_simp

/-- The transform undoes the inverse transform at every position below `2 ^ m`. -/
theorem dft_idft (m : ℕ) (X : ℕ → ℂ) (k : ℕ) (hk : k < 2 ^ m) : dft m (idft m X) k = X k := by
  have hX : idft m X = fun j => dftRing (itwiddle m 1) (2 ^ m) X j / 2 ^ m :=
    funext (idft_eq_dftRing m X)
  rw [dft_eq_dftRing, hX, dftRing_div, dftRing_inversion (by norm_num) (itwiddle m 1) (twiddle m 1)
    (by rw [mul_comm]; exact twiddle_mul_itwiddle m) m (itwiddle_half m) X k hk]
  field_simp

/-- The inverse radix-2 algorithm undoes the radix-2 algorithm at every position below `2 ^ m`. -/
theorem ifft_fft (m : ℕ) (x : ℕ → ℂ) (k : ℕ) (hk : k < 2 ^ m) : ifft m (fft m x) k = x k := by
  rw [ifft_eq_idft m _ k hk, idft_congr m _ (dft m x) (fun j hj => fft_eq_dft m x j hj),
    idft_dft m x k hk]

/-- The radix-2 algorithm undoes the inverse radix-2 algorithm at every position below `2 ^ m`. -/
theorem fft_ifft (m : ℕ) (X : ℕ → ℂ) (k : ℕ) (hk : k < 2 ^ m) : fft m (ifft m X) k = X k := by
  rw [fft_eq_dft m _ k hk, dft_congr m _ (idft m X) (fun j hj => ifft_eq_idft m X j hj),
    dft_idft m X k hk]

/-- The real part of `idft m X k`: `(Σ_j (Re X_j cos θ_jk - Im X_j sin θ_jk)) / 2 ^ m`,
`θ_jk = 2 π j k / 2 ^ m`. -/
theorem idft_re (m : ℕ) (X : ℕ → ℂ) (k : ℕ) :
    (idft m X k).re = (∑ j ∈ range (2 ^ m),
      ((X j).re * Real.cos (2 * Real.pi * j * k / 2 ^ m) -
        (X j).im * Real.sin (2 * Real.pi * j * k / 2 ^ m))) / 2 ^ m := by
  rw [idft, show (2 : ℂ) ^ m = ((2 ^ m : ℝ) : ℂ) by push_cast; ring, Complex.div_ofReal_re,
    Complex.re_sum]
  congr 1
  refine sum_congr rfl fun j _ => ?_
  rw [show 2 * (Real.pi : ℂ) * Complex.I * j * k / ((2 ^ m : ℝ) : ℂ) =
      ((2 * Real.pi * j * k / 2 ^ m : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.mul_re, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]

/-- The imaginary part of `idft m X k`: `(Σ_j (Re X_j sin θ_jk + Im X_j cos θ_jk)) / 2 ^ m`. -/
theorem idft_im (m : ℕ) (X : ℕ → ℂ) (k : ℕ) :
    (idft m X k).im = (∑ j ∈ range (2 ^ m),
      ((X j).re * Real.sin (2 * Real.pi * j * k / 2 ^ m) +
        (X j).im * Real.cos (2 * Real.pi * j * k / 2 ^ m))) / 2 ^ m := by
  rw [idft, show (2 : ℂ) ^ m = ((2 ^ m : ℝ) : ℂ) by push_cast; ring, Complex.div_ofReal_im,
    Complex.im_sum]
  congr 1
  refine sum_congr rfl fun j _ => ?_
  rw [show 2 * (Real.pi : ℂ) * Complex.I * j * k / ((2 ^ m : ℝ) : ℂ) =
      ((2 * Real.pi * j * k / 2 ^ m : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.mul_im, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]

end Library.Numerics.Fourier.Fft.Exact
