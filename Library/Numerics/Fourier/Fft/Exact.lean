module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

@[expose] public section

/-!
The exact iterative radix-2 transform of length `n = 2 ^ m`.  `bitrev m` reverses the low `m` bits
of an index, and `stages tw m x 0` is the signal `x` permuted by it.  Stage `s` combines the values
at `q` and `q + h`, `h = 2 ^ s`, for every `q` whose bit `s` is clear, into
`A q + w A (q + h)` at `q` and `A q - w A (q + h)` at `q + h`, with the factor `w = tw t` of the
table index `t = (q mod h) 2 ^ (m - 1 - s)`, which lies below `n / 2`.  After `m` stages,
`radix2_eq_dftRing` states that position `k` holds `Σ_(j < n) x j ω ^ (j k)` in every commutative
ring in which `ω ^ (n / 2) = -1` and the table holds `ω ^ t` for `t < n / 2`.  The proof shows that
after `s` stages each block of `2 ^ s` consecutive positions `b 2 ^ s + k` holds the transform of
length `2 ^ s` of the subsequence `x (bitrev (m - s) b + t 2 ^ (m - s))`.

Over `ℂ` with `ω = e ^ (-2 π i / n)`, `fft_eq_dft` states that `fft m x k` is the unnormalized
transform `dft m x k = Σ_(j < n) x j e ^ (-2 π i j k / n)` of the Fourier family's `dft`, and
`dft_re` and `dft_im` write its parts as the cosine and sine sums of that family's master theorems.
-/

namespace Library.Numerics.Fourier.Fft.Exact

open Finset

/-! ### Bit reversal -/

/-- The low `m` bits of `q` in reverse order: bit `i` of `q`, for `i < m`, is bit `m - 1 - i` of
the result. -/
def bitrev : ℕ → ℕ → ℕ
  | 0, _ => 0
  | m + 1, q => 2 * bitrev m q + q / 2 ^ m % 2

theorem bitrev_lt (m q : ℕ) : bitrev m q < 2 ^ m := by
  induction m with
  | zero => simp [bitrev]
  | succ m ih =>
    rw [bitrev, pow_succ]
    have : q / 2 ^ m % 2 < 2 := Nat.mod_lt _ (by norm_num)
    omega

/-- `bitrev m` reads only the low `m` bits. -/
theorem bitrev_add_mul_pow (m q c : ℕ) : bitrev m (q + c * 2 ^ m) = bitrev m q := by
  induction m generalizing c with
  | zero => rfl
  | succ m ih =>
    rw [bitrev, bitrev, show q + c * 2 ^ (m + 1) = q + 2 * c * 2 ^ m by ring, ih,
      Nat.add_mul_div_right _ _ (by positivity)]
    omega

/-- The low bit of `2 B + e` becomes the top bit. -/
theorem bitrev_two_mul_add (k B e : ℕ) (he : e < 2) :
    bitrev (k + 1) (2 * B + e) = bitrev k B + e * 2 ^ k := by
  induction k with
  | zero => simp only [bitrev, pow_zero, Nat.div_one, mul_zero, zero_add, mul_one]; omega
  | succ k ih =>
    have h1 : (2 * B + e) / 2 ^ (k + 1) = B / 2 ^ k := by
      rw [pow_succ', ← Nat.div_div_eq_div_mul, show (2 * B + e) / 2 = B by omega]
    rw [bitrev, ih, h1, bitrev, pow_succ]
    ring

/-- The top bit `e` of `r + e 2 ^ k` becomes the low bit. -/
theorem bitrev_add_top (k r e : ℕ) (hr : r < 2 ^ k) (he : e < 2) :
    bitrev (k + 1) (r + e * 2 ^ k) = 2 * bitrev k r + e := by
  rw [bitrev, bitrev_add_mul_pow, Nat.add_mul_div_right _ _ (by positivity), Nat.div_eq_of_lt hr]
  omega

/-- Bit reversal is an involution of the indices below `2 ^ m`. -/
theorem bitrev_bitrev (m q : ℕ) (hq : q < 2 ^ m) : bitrev m (bitrev m q) = q := by
  induction m generalizing q with
  | zero =>
    have : q = 0 := by simpa using hq
    subst this
    rfl
  | succ m ih =>
    obtain ⟨B, e, he, rfl⟩ : ∃ B e, e < 2 ∧ q = 2 * B + e :=
      ⟨q / 2, q % 2, Nat.mod_lt _ (by norm_num), (Nat.div_add_mod q 2).symm⟩
    have hB : B < 2 ^ m := by rw [pow_succ] at hq; omega
    rw [bitrev_two_mul_add m B e he, bitrev_add_top m _ e (bitrev_lt m B) he, ih B hB]

/-- The bit-reversal permutation of the indices below `2 ^ m`. -/
def bitrevPerm (m : ℕ) : Equiv.Perm (Fin (2 ^ m)) where
  toFun q := ⟨bitrev m q, bitrev_lt m q⟩
  invFun q := ⟨bitrev m q, bitrev_lt m q⟩
  left_inv q := Fin.ext (bitrev_bitrev m q q.2)
  right_inv q := Fin.ext (bitrev_bitrev m q q.2)

/-! ### The stages -/

variable {R : Type*}

/-- Stage `s` of the transform of length `2 ^ m`, with half size `h = 2 ^ s`: a position `q` whose
bit `s` is clear receives `A q + w A (q + h)`, and the position `q` whose bit `s` is set receives
`A (q - h) - w A q`, where `w = tw ((q mod h) 2 ^ (m - 1 - s))`. -/
def stage [Ring R] (tw : ℕ → R) (m s : ℕ) (A : ℕ → R) (q : ℕ) : R :=
  if q / 2 ^ s % 2 = 0 then A q + tw (q % 2 ^ s * 2 ^ (m - 1 - s)) * A (q + 2 ^ s)
  else A (q - 2 ^ s) - tw (q % 2 ^ s * 2 ^ (m - 1 - s)) * A q

/-- The values after the bit-reversal permutation and the first `s` stages. -/
def stages [Ring R] (tw : ℕ → R) (m : ℕ) (x : ℕ → R) : ℕ → ℕ → R
  | 0 => fun q => x (bitrev m q)
  | s + 1 => stage tw m s (stages tw m x s)

/-- The radix-2 transform of length `2 ^ m`: the permutation and all `m` stages. -/
def radix2 [Ring R] (tw : ℕ → R) (m : ℕ) (x : ℕ → R) : ℕ → R := stages tw m x m

/-- The transform `Σ_(j < n) x j ω ^ (j k)`. -/
def dftRing [Semiring R] (ω : R) (n : ℕ) (x : ℕ → R) (k : ℕ) : R :=
  ∑ j ∈ range n, x j * ω ^ (j * k)

/-- A sum over `2 N` indices as a sum over pairs of an even and an odd index. -/
theorem sum_range_two_mul {M : Type*} [AddCommMonoid M] (f : ℕ → M) (N : ℕ) :
    ∑ t ∈ range (2 * N), f t = ∑ t ∈ range N, (f (2 * t) + f (2 * t + 1)) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [show 2 * (N + 1) = 2 * N + 1 + 1 by ring, sum_range_succ, sum_range_succ, ih,
      sum_range_succ, add_assoc]

/-- The stage at the position `k = e 2 ^ s + K` of block `B` of size `2 ^ (s + 1)`, with `e` the
bit `s` of the position. -/
theorem stage_block [Ring R] (tw : ℕ → R) (m s : ℕ) (A : ℕ → R) (B K e : ℕ) (hK : K < 2 ^ s)
    (he : e < 2) :
    stage tw m s A (B * 2 ^ (s + 1) + (e * 2 ^ s + K)) =
      A (2 * B * 2 ^ s + K) +
        (-1) ^ e * tw (K * 2 ^ (m - 1 - s)) * A ((2 * B + 1) * 2 ^ s + K) := by
  have hq : B * 2 ^ (s + 1) + (e * 2 ^ s + K) = (2 * B + e) * 2 ^ s + K := by ring
  have hdiv : ((2 * B + e) * 2 ^ s + K) / 2 ^ s = 2 * B + e := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by positivity), Nat.div_eq_of_lt hK, zero_add]
  have hmod : ((2 * B + e) * 2 ^ s + K) % 2 ^ s = K := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hK]
  rw [hq]
  unfold stage
  rw [hdiv, hmod]
  rcases (by omega : e = 0 ∨ e = 1) with rfl | rfl
  · rw [ite_eq_left (by omega), pow_zero, one_mul, add_zero,
      show 2 * B * 2 ^ s + K + 2 ^ s = (2 * B + 1) * 2 ^ s + K by ring]
  · rw [ite_eq_right (by omega), pow_one, neg_one_mul, neg_mul, ← sub_eq_add_neg,
      show (2 * B + 1) * 2 ^ s + K = 2 * B * 2 ^ s + K + 2 ^ s by ring, Nat.add_sub_cancel]

/-- After `s` stages, position `k < 2 ^ s` of block `b` holds the transform of length `2 ^ s` of
the subsequence `x (bitrev (m - s) b + t 2 ^ (m - s))`, with the factor `ω ^ (2 ^ (m - s))`. -/
theorem stages_eq [CommRing R] (ω : R) (tw : ℕ → R) (m : ℕ) (x : ℕ → R)
    (htw : ∀ t < 2 ^ m / 2, tw t = ω ^ t) (hω : 0 < m → ω ^ 2 ^ (m - 1) = -1) :
    ∀ s ≤ m, ∀ b < 2 ^ (m - s), ∀ k < 2 ^ s,
      stages tw m x s (b * 2 ^ s + k) =
        ∑ t ∈ range (2 ^ s), x (bitrev (m - s) b + t * 2 ^ (m - s)) *
          ω ^ (2 ^ (m - s) * t * k) := by
  intro s
  induction s with
  | zero =>
    intro _ b _ k hk
    have hk0 : k = 0 := by simpa using hk
    subst hk0
    simp [stages]
  | succ s ih =>
    intro hs B hB k hk
    obtain ⟨a, rfl⟩ : ∃ a, m = a + s + 1 := ⟨m - s - 1, by omega⟩
    have e1 : a + s + 1 - (s + 1) = a := by omega
    have e2 : a + s + 1 - s = a + 1 := by omega
    have e3 : a + s + 1 - 1 - s = a := by omega
    have e4 : a + s + 1 - 1 = a + s := by omega
    rw [e1] at hB ⊢
    have hω1 : ω ^ 2 ^ (a + s) = -1 := by rw [← e4]; exact hω (by omega)
    have hω2 : ω ^ 2 ^ (a + s + 1) = 1 := by
      rw [pow_succ, pow_mul, hω1]
      norm_num
    have hK : k % 2 ^ s < 2 ^ s := Nat.mod_lt _ (by positivity)
    have he : k / 2 ^ s < 2 := by
      rw [Nat.div_lt_iff_lt_mul (by positivity)]
      rw [pow_succ] at hk
      omega
    have hk' : k = k / 2 ^ s * 2 ^ s + k % 2 ^ s := by
      rw [mul_comm]
      exact (Nat.div_add_mod k (2 ^ s)).symm
    set K := k % 2 ^ s
    set e := k / 2 ^ s
    have hB0 : 2 * B < 2 ^ (a + s + 1 - s) := by rw [e2, pow_succ]; omega
    have hB1 : 2 * B + 1 < 2 ^ (a + s + 1 - s) := by rw [e2, pow_succ]; omega
    have hb0 : bitrev (a + 1) (2 * B) = bitrev a B := by
      simpa using bitrev_two_mul_add a B 0 (by norm_num)
    have hb1 : bitrev (a + 1) (2 * B + 1) = bitrev a B + 2 ^ a := by
      simpa using bitrev_two_mul_add a B 1 (by norm_num)
    have htK : tw (K * 2 ^ a) = ω ^ (K * 2 ^ a) := by
      refine htw _ ?_
      rw [pow_succ, Nat.mul_div_cancel _ (by norm_num), pow_add, mul_comm (2 ^ a)]
      exact Nat.mul_lt_mul_of_pos_right hK (by positivity)
    rw [hk', stages, stage_block tw _ s _ B K e hK he, e3, htK, ih (by omega) (2 * B) hB0 K hK,
      ih (by omega) (2 * B + 1) hB1 K hK, e2, hb0, hb1, show (2 : ℕ) ^ (s + 1) = 2 * 2 ^ s from
      pow_succ' 2 s, sum_range_two_mul, mul_sum,
      ← sum_add_distrib]
    have hper : ∀ X c, ω ^ (X + 2 ^ (a + s + 1) * c) = ω ^ X := fun X c => by
      rw [pow_add, pow_mul, hω2, one_pow, mul_one]
    have hsgn : ∀ X, ω ^ (X + 2 ^ (a + s) * e) = ω ^ X * (-1) ^ e := fun X => by
      rw [pow_add, pow_mul, hω1]
    refine sum_congr rfl fun t _ => ?_
    rw [show bitrev a B + 2 * t * 2 ^ a = bitrev a B + t * 2 ^ (a + 1) by ring,
      show bitrev a B + (2 * t + 1) * 2 ^ a = bitrev a B + 2 ^ a + t * 2 ^ (a + 1) by ring,
      show 2 ^ a * (2 * t) * (e * 2 ^ s + K) = 2 ^ (a + 1) * t * K + 2 ^ (a + s + 1) * (t * e) by
        ring,
      show 2 ^ a * (2 * t + 1) * (e * 2 ^ s + K) =
        2 ^ (a + 1) * t * K + K * 2 ^ a + 2 ^ (a + s) * e + 2 ^ (a + s + 1) * (t * e) by ring,
      hper, hper, hsgn, pow_add ω (2 ^ (a + 1) * t * K)]
    ring

/-- The radix-2 transform equals the transform `Σ_(j < 2 ^ m) x j ω ^ (j k)` at every position
`k < 2 ^ m`, when the table holds `ω ^ t` below `2 ^ m / 2`, the indices that the stages read, and
`ω ^ (2 ^ (m - 1)) = -1` for `m > 0`. -/
theorem radix2_eq_dftRing [CommRing R] (ω : R) (tw : ℕ → R) (m : ℕ) (x : ℕ → R)
    (htw : ∀ t < 2 ^ m / 2, tw t = ω ^ t) (hω : 0 < m → ω ^ 2 ^ (m - 1) = -1) (k : ℕ)
    (hk : k < 2 ^ m) : radix2 tw m x k = dftRing ω (2 ^ m) x k := by
  have h := stages_eq ω tw m x htw hω m le_rfl 0 (by simp) k hk
  simp only [Nat.sub_self, pow_zero, zero_mul, zero_add, mul_one, one_mul, bitrev] at h
  rw [radix2, h, dftRing]

/-! ### The complex transform -/

/-- The factor `e ^ (-2 π i t / 2 ^ m)`. -/
noncomputable def twiddle (m t : ℕ) : ℂ := Complex.exp (-2 * Real.pi * Complex.I * t / 2 ^ m)

/-- The radix-2 transform of length `2 ^ m` with the table `twiddle m`. -/
noncomputable def fft (m : ℕ) (x : ℕ → ℂ) : ℕ → ℂ := radix2 (twiddle m) m x

/-- The unnormalized transform with the negative sign, `Σ_(j < 2 ^ m) x j e ^ (-2 π i j k / 2 ^ m)`. -/
noncomputable def dft (m : ℕ) (x : ℕ → ℂ) (k : ℕ) : ℂ :=
  ∑ j ∈ range (2 ^ m), x j * Complex.exp (-2 * Real.pi * Complex.I * j * k / 2 ^ m)

theorem twiddle_pow (m t : ℕ) : twiddle m 1 ^ t = twiddle m t := by
  rw [twiddle, twiddle, ← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

theorem twiddle_half (m : ℕ) (hm : 0 < m) : twiddle m 1 ^ 2 ^ (m - 1) = -1 := by
  obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  rw [twiddle_pow, twiddle, Nat.add_sub_cancel,
    show -2 * (Real.pi : ℂ) * Complex.I * ((2 ^ m : ℕ) : ℂ) / 2 ^ (m + 1) = -(Real.pi * Complex.I) by
      push_cast
      field_simp
      ring,
    Complex.exp_neg, Complex.exp_pi_mul_I]
  norm_num

/-- The radix-2 transform with the twiddle table `e ^ (-2 π i t / 2 ^ m)` equals the discrete
Fourier transform at every position `k < 2 ^ m`. -/
theorem fft_eq_dft (m : ℕ) (x : ℕ → ℂ) (k : ℕ) (hk : k < 2 ^ m) : fft m x k = dft m x k := by
  rw [fft, radix2_eq_dftRing (twiddle m 1) (twiddle m) m x (fun t _ => (twiddle_pow m t).symm)
    (twiddle_half m) k hk, dftRing, dft]
  refine sum_congr rfl fun j _ => ?_
  rw [twiddle_pow, twiddle]
  congr 2
  push_cast
  ring

/-- The real part of `dft m x k`: `Σ_j (Re x_j cos θ_jk + Im x_j sin θ_jk)`,
`θ_jk = 2 π j k / 2 ^ m`. -/
theorem dft_re (m : ℕ) (x : ℕ → ℂ) (k : ℕ) :
    (dft m x k).re = ∑ j ∈ range (2 ^ m),
      ((x j).re * Real.cos (2 * Real.pi * j * k / 2 ^ m) +
        (x j).im * Real.sin (2 * Real.pi * j * k / 2 ^ m)) := by
  rw [dft, Complex.re_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [show -2 * (Real.pi : ℂ) * Complex.I * j * k / 2 ^ m =
      ((-(2 * Real.pi * j * k / 2 ^ m) : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.mul_re, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, Real.cos_neg,
    Real.sin_neg]
  ring

/-- The imaginary part of `dft m x k`: `Σ_j (Im x_j cos θ_jk - Re x_j sin θ_jk)`. -/
theorem dft_im (m : ℕ) (x : ℕ → ℂ) (k : ℕ) :
    (dft m x k).im = ∑ j ∈ range (2 ^ m),
      ((x j).im * Real.cos (2 * Real.pi * j * k / 2 ^ m) -
        (x j).re * Real.sin (2 * Real.pi * j * k / 2 ^ m)) := by
  rw [dft, Complex.im_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [show -2 * (Real.pi : ℂ) * Complex.I * j * k / 2 ^ m =
      ((-(2 * Real.pi * j * k / 2 ^ m) : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.mul_im, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, Real.cos_neg,
    Real.sin_neg]
  ring

end Library.Numerics.Fourier.Fft.Exact
