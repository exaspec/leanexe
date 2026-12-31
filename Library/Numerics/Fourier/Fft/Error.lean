module

public import Library.Numerics.Fourier.Fft.Check
public import Library.Numerics.Fourier.Fft.Butterfly
public import Library.Numerics.Fourier.Twiddle

@[expose] public section

/-!
The error of `fft` against the exact transform.  `sig xs` is the signal of the interleaved floats
`xs` as complex numbers, and `mass x m s b` is the sum of `‖x j‖` over the subsequence of block `b`
after `s` stages, the indices `bitrev (m - s) b + t 2 ^ (m - s)` for `t < 2 ^ s`.  By
`Exact.stages_eq` and `‖e ^ (iθ)‖ = 1`, the exact values of block `b` have modulus at most its
mass (`stages_norm_le`), and the masses of blocks `2 B` and `2 B + 1` add up to that of block `B`
one stage later (`mass_succ`).

`stage_error` is the induction over the stages: after `s` stages every position of block `b` is a
pair of finite floats within `((1 + κ) ^ s - 1) mass b + 7 ((2 (1 + κ)) ^ s - 1) / 2 ^ 1075` of
the exact value, with `κ = 35 / 2 ^ 53`.  The half-turn table has error at most 15 units of
roundoff per coordinate, so the modulus error is at most 22 units.  The arithmetic adds at most
13 units.  `fft_error` states the result for the last stage, with the bound
written as `m (5 / 2 ^ 49) M + n / 2 ^ 1072` for `M = Σ_j (|a_j| + |b_j|)`.
-/

namespace Library.Numerics.Fourier.Fft

open CodeLib.IEEE64 (value Finite)
open LeanExe.ProofKit.F64Approx LeanExe.Dialect Finset
open Library.Numerics.Reductions.Binary64 (finite_get)

set_option exponentiation.threshold 4096

/-- The signal of the interleaved floats `xs`. -/
noncomputable def sig (xs : Array Float) (j : ℕ) : ℂ := cpx xs[2 * j]! xs[2 * j + 1]!

/-- The sum of `‖x j‖` over the subsequence of block `b` after `s` stages of a transform of
`2 ^ m` values. -/
noncomputable def mass (x : ℕ → ℂ) (m s b : ℕ) : ℝ :=
  ∑ t ∈ range (2 ^ s), ‖x (Exact.bitrev (m - s) b + t * 2 ^ (m - s))‖

theorem mass_nonneg (x : ℕ → ℂ) (m s b : ℕ) : 0 ≤ mass x m s b :=
  sum_nonneg fun _ _ => norm_nonneg _

/-! ### The exact factors -/

theorem twiddle_arg (m t : ℕ) :
    -2 * (Real.pi : ℂ) * Complex.I * t / 2 ^ m = ((-(2 * Real.pi * t / 2 ^ m) : ℝ) : ℂ) * Complex.I := by
  push_cast
  ring

theorem norm_twiddle (m t : ℕ) : ‖Exact.twiddle m t‖ = 1 := by
  rw [Exact.twiddle, twiddle_arg, Complex.norm_exp_ofReal_mul_I]

theorem twiddle_re (m t : ℕ) : (Exact.twiddle m t).re = Real.cos (2 * Real.pi * t / 2 ^ m) := by
  rw [Exact.twiddle, twiddle_arg, Complex.exp_ofReal_mul_I_re, Real.cos_neg]

theorem twiddle_im (m t : ℕ) : (Exact.twiddle m t).im = -Real.sin (2 * Real.pi * t / 2 ^ m) := by
  rw [Exact.twiddle, twiddle_arg, Complex.exp_ofReal_mul_I_im, Real.sin_neg]

/-! ### Masses -/

/-- The exact values of a block have modulus at most its mass. -/
theorem stages_norm_le (x : ℕ → ℂ) (m s : ℕ) (hs : s ≤ m) (b : ℕ) (hb : b < 2 ^ (m - s)) (k : ℕ)
    (hk : k < 2 ^ s) :
    ‖Exact.stages (Exact.twiddle m) m x s (b * 2 ^ s + k)‖ ≤ mass x m s b := by
  rw [Exact.stages_eq (Exact.twiddle m 1) (Exact.twiddle m) m x
    (fun t _ => (Exact.twiddle_pow m t).symm) (Exact.twiddle_half m) s hs b hb k hk]
  refine (norm_sum_le _ _).trans (le_of_eq (sum_congr rfl fun t _ => ?_))
  rw [norm_mul, norm_pow, norm_twiddle, one_pow, mul_one]

/-- The mass of block `B` after `s + 1` stages is the sum of those of blocks `2 B` and `2 B + 1`
after `s` stages. -/
theorem mass_succ (x : ℕ → ℂ) (m s B : ℕ) (hs : s < m) :
    mass x m (s + 1) B = mass x m s (2 * B) + mass x m s (2 * B + 1) := by
  obtain ⟨a, rfl⟩ : ∃ a, m = a + s + 1 := ⟨m - s - 1, by omega⟩
  have e1 : a + s + 1 - (s + 1) = a := by omega
  have e2 : a + s + 1 - s = a + 1 := by omega
  have hb0 : Exact.bitrev (a + 1) (2 * B) = Exact.bitrev a B := by
    simpa using Exact.bitrev_two_mul_add a B 0 (by norm_num)
  have hb1 : Exact.bitrev (a + 1) (2 * B + 1) = Exact.bitrev a B + 2 ^ a := by
    simpa using Exact.bitrev_two_mul_add a B 1 (by norm_num)
  unfold mass
  rw [e1, e2, hb0, hb1, show (2 : ℕ) ^ (s + 1) = 2 * 2 ^ s from pow_succ' 2 s,
    Exact.sum_range_two_mul, sum_add_distrib]
  congr 1
  · refine sum_congr rfl fun t _ => ?_
    rw [show Exact.bitrev a B + 2 * t * 2 ^ a = Exact.bitrev a B + t * 2 ^ (a + 1) by ring]
  · refine sum_congr rfl fun t _ => ?_
    rw [show Exact.bitrev a B + (2 * t + 1) * 2 ^ a = Exact.bitrev a B + 2 ^ a + t * 2 ^ (a + 1) by
      ring]

/-- The mass of every block is at most the whole mass. -/
theorem mass_le (x : ℕ → ℂ) (m : ℕ) : ∀ d s b, s + d = m → mass x m s b ≤ mass x m m (b / 2 ^ d) := by
  intro d
  induction d with
  | zero => intro s b h; subst h; simp
  | succ d ih =>
    intro s b h
    have h1 := mass_succ x m s (b / 2) (by omega)
    have h2 : mass x m s b ≤ mass x m (s + 1) (b / 2) := by
      rw [h1]
      rcases Nat.even_or_odd b with ⟨r, hr⟩ | ⟨r, hr⟩
      · rw [show 2 * (b / 2) = b by omega]
        linarith [mass_nonneg x m s (b + 1)]
      · rw [show 2 * (b / 2) + 1 = b by omega]
        linarith [mass_nonneg x m s (2 * (b / 2))]
    refine h2.trans ?_
    have := ih (s + 1) (b / 2) (by omega)
    rwa [Nat.div_div_eq_div_mul, ← pow_succ'] at this

/-- The whole mass is the sum of the moduli of the signal. -/
theorem mass_total (x : ℕ → ℂ) (m : ℕ) : mass x m m 0 = ∑ j ∈ range (2 ^ m), ‖x j‖ := by
  unfold mass
  simp [Exact.bitrev]

/-- The whole mass is at most `Σ_j (|a_j| + |b_j|)`. -/
theorem mass_total_le (xs : Array Float) (m : ℕ) :
    mass (sig xs) m m 0 ≤
      ∑ j ∈ range (2 ^ m), (|value xs[2 * j]!.toBits| + |value xs[2 * j + 1]!.toBits|) := by
  rw [mass_total]
  exact sum_le_sum fun j _ => Complex.norm_le_abs_re_add_abs_im _

/-! ### The bounds of the stages -/

/-- The growth of the relative error per stage. -/
noncomputable def kappa : ℝ := 35 / 2 ^ 53

/-- The relative error after `s` stages, `(1 + κ) ^ s - 1`. -/
noncomputable def relErr (s : ℕ) : ℝ := (1 + kappa) ^ s - 1

/-- The absolute error after `s` stages, `7 ((2 (1 + κ)) ^ s - 1) / 2 ^ 1075`. -/
noncomputable def absErr (s : ℕ) : ℝ := 7 / 2 ^ 1075 * ((2 * (1 + kappa)) ^ s - 1)

theorem relErr_nonneg (s : ℕ) : 0 ≤ relErr s := by
  have : (1 : ℝ) ≤ (1 + kappa) ^ s := one_le_pow₀ (by unfold kappa; norm_num)
  unfold relErr; linarith

theorem absErr_nonneg (s : ℕ) : 0 ≤ absErr s := by
  have : (1 : ℝ) ≤ (2 * (1 + kappa)) ^ s := one_le_pow₀ (by unfold kappa; norm_num)
  unfold absErr
  have : (0 : ℝ) ≤ (2 * (1 + kappa)) ^ s - 1 := by linarith
  positivity

theorem relErr_succ (s : ℕ) : relErr (s + 1) = (1 + kappa) * relErr s + kappa := by
  unfold relErr; ring

theorem absErr_succ (s : ℕ) : 2 * (1 + kappa) * absErr s + 7 / 2 ^ 1075 ≤ absErr (s + 1) := by
  unfold absErr
  have hk : (0 : ℝ) ≤ kappa := by unfold kappa; positivity
  rw [pow_succ (2 * (1 + kappa)) s]
  have key : 7 / 2 ^ 1075 * ((2 * (1 + kappa)) ^ s * (2 * (1 + kappa)) - 1) -
      (2 * (1 + kappa) * (7 / 2 ^ 1075 * ((2 * (1 + kappa)) ^ s - 1)) + 7 / 2 ^ 1075) =
      14 / 2 ^ 1075 * kappa := by ring
  have : (0 : ℝ) ≤ 14 / 2 ^ 1075 * kappa := by positivity
  linarith

/-- `(1 + κ) ^ s - 1 ≤ 36 s / 2 ^ 53` for `s ≤ 64`. -/
theorem relErr_le_tight (s : ℕ) (hs : s ≤ 64) : relErr s ≤ 36 * s / 2 ^ 53 := by
  have h1 : 1 + kappa ≤ (1 + 1 / 2 ^ 53 : ℝ) ^ 35 := by
    have := one_add_mul_le_pow (show (-2 : ℝ) ≤ 1 / 2 ^ 53 by norm_num) 35
    unfold kappa
    norm_num at this ⊢
  have h2 : (1 + kappa) ^ s ≤ (1 + 1 / 2 ^ 53 : ℝ) ^ (35 * s) := by
    rw [pow_mul]
    exact pow_le_pow_left₀ (by unfold kappa; positivity) h1 s
  have hs' : (s : ℝ) ≤ 64 := by exact_mod_cast hs
  have h3 := Library.Numerics.Reductions.SumError.gamma_pow 53 (35 * s) (by push_cast; linarith)
  have h4 : ((35 * s : ℕ) : ℝ) / (2 ^ 53 - ((35 * s : ℕ) : ℝ)) ≤ 36 * s / 2 ^ 53 := by
    push_cast
    have hs0 : (0 : ℝ) ≤ s := Nat.cast_nonneg s
    rw [div_le_div_iff₀ (by linarith) (by positivity)]
    nlinarith
  unfold relErr
  linarith

theorem relErr_le (s : ℕ) (hs : s ≤ 64) : relErr s ≤ 80 * s / 2 ^ 53 := by
  have := relErr_le_tight s hs
  linarith [Nat.cast_nonneg (α := ℝ) s]

theorem kappa_le : kappa ≤ 1 := by unfold kappa; norm_num

theorem absErr_le (s : ℕ) (hs : s ≤ 64) : absErr s ≤ 1 := by
  unfold absErr
  have h1 : (2 * (1 + kappa)) ^ s ≤ (4 : ℝ) ^ 64 := by
    calc (2 * (1 + kappa)) ^ s ≤ (4 : ℝ) ^ s :=
          pow_le_pow_left₀ (by unfold kappa; positivity) (by linarith [kappa_le]) s
      _ ≤ 4 ^ 64 := pow_le_pow_right₀ (by norm_num) hs
  have : (7 : ℝ) / 2 ^ 1075 * (4 ^ 64 - 1) ≤ 1 := by norm_num
  have h0 : (0 : ℝ) ≤ 7 / 2 ^ 1075 := by positivity
  nlinarith

/-- One stage of the recurrence of the bounds. -/
theorem step_bound (E H mU mV err : ℝ) (hE : 0 ≤ E) (hH : 0 ≤ H) (hmU : 0 ≤ mU) (hmV : 0 ≤ mV)
    (h : err ≤ (E * mU + H) + (1 + 22 / 2 ^ 53) * (E * mV + H) + mV * (22 / 2 ^ 53) +
      (2 * (mU + (E * mU + H)) + 13 * (mV + (E * mV + H))) / 2 ^ 53 + 7 / 2 ^ 1075) :
    err ≤ ((1 + kappa) * E + kappa) * (mU + mV) + (2 * (1 + kappa) * H + 7 / 2 ^ 1075) := by
  unfold kappa
  have h1 := mul_nonneg hE hmU
  have h2 := mul_nonneg hE hmV
  linarith

/-- The bound after `m ≤ 28` stages using the half-turn table. -/
theorem final_bound_tight (m : ℕ) (hm : m ≤ 28) (Mx M : ℝ) (hMx : 0 ≤ Mx) (hM : Mx ≤ M) :
    relErr m * Mx + absErr m ≤ m * (36 / 2 ^ 53) * M + 2 ^ m / 2 ^ 1072 := by
  have h1 := relErr_le_tight m (by omega)
  have hm' : (m : ℝ) ≤ 28 := by exact_mod_cast hm
  have hr0 := relErr_nonneg m
  have e1 : relErr m * Mx ≤ m * (36 / 2 ^ 53) * M := by
    calc relErr m * Mx ≤ (36 * m / 2 ^ 53) * Mx := mul_le_mul_of_nonneg_right h1 hMx
      _ = m * (36 / 2 ^ 53) * Mx := by ring
      _ ≤ m * (36 / 2 ^ 53) * M := mul_le_mul_of_nonneg_left hM (by positivity)
  have e2 : absErr m ≤ 2 ^ m / 2 ^ 1072 := by
    unfold absErr
    have hp : (1 + kappa) ^ m ≤ 1 + 36 * 28 / 2 ^ 53 := by
      unfold relErr at h1
      have : 36 * (m : ℝ) / 2 ^ 53 ≤ 36 * 28 / 2 ^ 53 := by
        apply div_le_div_of_nonneg_right _ (by positivity); linarith
      linarith
    have h2m : (0 : ℝ) < 2 ^ m := by positivity
    rw [mul_pow]
    have : (2 : ℝ) ^ m * (1 + kappa) ^ m ≤ 2 ^ m * (1 + 36 * 28 / 2 ^ 53) :=
      mul_le_mul_of_nonneg_left hp h2m.le
    have : (7 : ℝ) / 2 ^ 1075 * (1 + 36 * 28 / 2 ^ 53) ≤ 1 / 2 ^ 1072 := by norm_num
    have h3 : (7 : ℝ) / 2 ^ 1075 * (2 ^ m * (1 + kappa) ^ m - 1) ≤
        7 / 2 ^ 1075 * (2 ^ m * (1 + 36 * 28 / 2 ^ 53)) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity); linarith
    calc _ ≤ 7 / 2 ^ 1075 * (2 ^ m * (1 + 36 * 28 / 2 ^ 53)) := h3
      _ = 2 ^ m * (7 / 2 ^ 1075 * (1 + 36 * 28 / 2 ^ 53)) := by ring
      _ ≤ 2 ^ m * (1 / 2 ^ 1072) := mul_le_mul_of_nonneg_left this h2m.le
      _ = 2 ^ m / 2 ^ 1072 := by ring
  linarith

theorem final_bound (m : ℕ) (hm : m ≤ 28) (Mx M : ℝ) (hMx : 0 ≤ Mx) (hM : Mx ≤ M) :
    relErr m * Mx + absErr m ≤ m * (5 / 2 ^ 49) * M + 2 ^ m / 2 ^ 1072 := by
  refine (final_bound_tight m hm Mx M hMx hM).trans (add_le_add ?_ le_rfl)
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by norm_num)
    (Nat.cast_nonneg m)) (hMx.trans hM)

/-! ### The stages of `fft` -/

/-- The twiddle table of `fft` for `2 ^ m` values. -/
def table (m : ℕ) : Array (Float × Float) :=
  LeanExe.build (UInt64.ofNat (2 ^ m) / 2) fun t =>
    Library.Numerics.Fourier.twiddle (UInt64.ofNat (2 ^ m)) t

/-- The bit-reversed copy of `fft` for `2 ^ m` values. -/
def copy (xs : Array Float) (m : ℕ) : Array Float :=
  LeanExe.build (2 * UInt64.ofNat (2 ^ m)) fun i =>
    xs[(2 * reverse (UInt64.ofNat m) (i / 2) + i % 2).toNat]!

/-- The transform proper of `2 ^ m` values: the last buffer after the stages. -/
def core (xs : Array Float) (m : ℕ) : Array Float :=
  bufs (table m) (UInt64.ofNat (2 ^ m)) (copy xs m) m

theorem fft_eq_bufs (xs : Array Float) (m : ℕ) (hsz : xs.size = 2 * 2 ^ m) (hm : m < 62)
    (hok : massOk xs 0 xs.size.toUInt64 = true) :
    fft xs = bufs (table m) (UInt64.ofNat (2 ^ m)) (copy xs m) m :=
  fftWith_eq _ _ xs m hsz hm hok

theorem two_pow_toNat (m : ℕ) (hm : m < 62) :
    (2 * UInt64.ofNat (2 ^ m)).toNat = 2 * 2 ^ m := by
  have : 2 ^ m < 2 ^ 62 := Nat.pow_lt_pow_right (by norm_num) hm
  rw [UInt64.toNat_mul, toNat_ofNat_lt (by omega)]
  simp only [UInt64.reduceToNat]
  omega

/-- The table entry `t < 2 ^ m / 2` approximates the parts of `Exact.twiddle m t` as
`cpx c (-s)`. -/
theorem table_approx_tight (m t : ℕ) (hm : m ≤ 28) (ht : t < 2 ^ m / 2) :
    FApprox (table m)[t]!.1 (Exact.twiddle m t).re (15 / 2 ^ 53) ∧
      FApprox (table m)[t]!.2 (-(Exact.twiddle m t).im) (15 / 2 ^ 53) := by
  have hp : 2 ^ m ≤ 2 ^ 28 := Nat.pow_le_pow_right (by norm_num) hm
  have hn : (UInt64.ofNat (2 ^ m)).toNat = 2 ^ m := toNat_ofNat_lt (by omega)
  have hh : (UInt64.ofNat (2 ^ m) / 2).toNat = 2 ^ m / 2 := by
    rw [UInt64.toNat_div, hn]; rfl
  have htt : (UInt64.ofNat t).toNat = t := toNat_ofNat_lt (by omega)
  have hget : (table m)[t]! = Library.Numerics.Fourier.twiddle (UInt64.ofNat (2 ^ m)) (UInt64.ofNat t) :=
    build_get (by rw [hh]; exact ht)
  obtain ⟨f1, f2, b1, b2⟩ := Library.Numerics.Fourier.twiddle_half (UInt64.ofNat (2 ^ m))
    (UInt64.ofNat t) (by rw [hn]; positivity) (by rw [hn, htt]; omega) (by rw [hn]; omega)
  rw [hn, htt, show ((2 ^ m : ℕ) : ℝ) = (2 : ℝ) ^ m by push_cast; ring] at b1 b2
  rw [hget, twiddle_re, twiddle_im, neg_neg]
  exact ⟨⟨f1, b1⟩, ⟨f2, b2⟩⟩

theorem table_approx (m t : ℕ) (hm : m ≤ 28) (ht : t < 2 ^ m / 2) :
    FApprox (table m)[t]!.1 (Exact.twiddle m t).re (1 / 2 ^ 48) ∧
      FApprox (table m)[t]!.2 (-(Exact.twiddle m t).im) (1 / 2 ^ 48) := by
  obtain ⟨hc, hs⟩ := table_approx_tight m t hm ht
  exact ⟨hc.mono (by norm_num), hs.mono (by norm_num)⟩

/-- After `s` stages, every position of block `b` holds two finite floats within
`relErr s * mass b + absErr s` of the exact value of `Exact.stages`. -/
theorem stage_error (xs : Array Float) (m : ℕ) (hm : m ≤ 28) (hf : ∀ v ∈ xs, Finite v.toBits)
    (hM : mass (sig xs) m m 0 ≤ 2 ^ 1000) :
    ∀ s ≤ m, ∀ b < 2 ^ (m - s), ∀ k < 2 ^ s,
      Finite (bufs (table m) (UInt64.ofNat (2 ^ m)) (copy xs m) s)[2 * (b * 2 ^ s + k)]!.toBits ∧
      Finite (bufs (table m) (UInt64.ofNat (2 ^ m)) (copy xs m) s)[2 * (b * 2 ^ s + k) + 1]!.toBits ∧
      ‖cpx (bufs (table m) (UInt64.ofNat (2 ^ m)) (copy xs m) s)[2 * (b * 2 ^ s + k)]!
          (bufs (table m) (UInt64.ofNat (2 ^ m)) (copy xs m) s)[2 * (b * 2 ^ s + k) + 1]! -
          Exact.stages (Exact.twiddle m) m (sig xs) s (b * 2 ^ s + k)‖ ≤
        relErr s * mass (sig xs) m s b + absErr s := by
  intro s
  induction s with
  | zero =>
    intro _ b hb k hk
    have hk0 : k = 0 := by simpa using hk
    subst hk0
    have hb' : b < 2 ^ m := by simpa using hb
    have c0 := copy_get xs m b 0 (by omega) hb' (by norm_num)
    have c1 := copy_get xs m b 1 (by omega) hb' (by norm_num)
    simp only [add_zero] at c0
    simp only [pow_zero, mul_one, add_zero, bufs]
    rw [show LeanExe.build (2 * UInt64.ofNat (2 ^ m)) (fun i =>
        xs[(2 * reverse (UInt64.ofNat m) (i / 2) + i % 2).toNat]!) = copy xs m from rfl] at c0 c1
    rw [c0, c1]
    refine ⟨finite_get xs hf _, finite_get xs hf _, ?_⟩
    simp [Exact.stages, sig, relErr, absErr]
  | succ s ih =>
    intro hs B hB k hk
    obtain ⟨d, rfl⟩ : ∃ d, m = d + s + 1 := ⟨m - s - 1, by omega⟩
    have e1 : d + s + 1 - (s + 1) = d := by omega
    have e2 : d + s + 1 - s = d + 1 := by omega
    have e3 : d + s + 1 - 1 - s = d := by omega
    rw [e1] at hB
    have hK : k % 2 ^ s < 2 ^ s := Nat.mod_lt _ (by positivity)
    have he : k / 2 ^ s < 2 := by
      rw [Nat.div_lt_iff_lt_mul (by positivity)]
      rw [pow_succ] at hk
      omega
    have hkk : k = k / 2 ^ s * 2 ^ s + k % 2 ^ s := by
      rw [mul_comm]; exact (Nat.div_add_mod k (2 ^ s)).symm
    set K := k % 2 ^ s with hKdef
    set e := k / 2 ^ s with hedef
    have hq : B * 2 ^ (s + 1) + k = (2 * B + e) * 2 ^ s + K := by rw [hkk, pow_succ]; ring
    have hBd : B * 2 ^ (s + 1) < 2 ^ d * 2 ^ (s + 1) := Nat.mul_lt_mul_of_pos_right hB (by positivity)
    have hqlt : (2 * B + e) * 2 ^ s + K < 2 ^ (d + s + 1) := by
      rw [← hq, show d + s + 1 = d + (s + 1) by omega, pow_add 2 d (s + 1)]
      have : B * 2 ^ (s + 1) + 2 ^ (s + 1) ≤ 2 ^ d * 2 ^ (s + 1) := by
        have := Nat.mul_le_mul_right (2 ^ (s + 1)) (show B + 1 ≤ 2 ^ d by omega)
        linarith
      omega
    have h62 : 2 ^ (d + s + 1) ≤ 2 ^ 28 := Nat.pow_le_pow_right (by norm_num) hm
    have h2n := two_pow_toNat (d + s + 1) (by omega)
    have hbuf : bufs (table (d + s + 1)) (UInt64.ofNat (2 ^ (d + s + 1))) (copy xs (d + s + 1))
        (s + 1) = LeanExe.build (2 * UInt64.ofNat (2 ^ (d + s + 1)))
          (entry (table (d + s + 1)) (UInt64.ofNat (2 ^ (d + s + 1))) (UInt64.ofNat s)
            (bufs (table (d + s + 1)) (UInt64.ofNat (2 ^ (d + s + 1))) (copy xs (d + s + 1)) s)) :=
      rfl
    rw [hq, hbuf, build_get (by rw [h2n]; omega), build_get (by rw [h2n]; omega)]
    obtain ⟨r0, r1⟩ := entry_block (table (d + s + 1))
      (bufs (table (d + s + 1)) (UInt64.ofNat (2 ^ (d + s + 1))) (copy xs (d + s + 1)) s)
      d s B K e (by omega) hK he hqlt
    rw [r0, r1]
    -- the exact value
    have hst : Exact.stages (Exact.twiddle (d + s + 1)) (d + s + 1) (sig xs) (s + 1)
        ((2 * B + e) * 2 ^ s + K) =
        Exact.stages (Exact.twiddle (d + s + 1)) (d + s + 1) (sig xs) s (2 * B * 2 ^ s + K) +
          (-1) ^ e * Exact.twiddle (d + s + 1) (K * 2 ^ d) *
            Exact.stages (Exact.twiddle (d + s + 1)) (d + s + 1) (sig xs) s
              ((2 * B + 1) * 2 ^ s + K) := by
      rw [show (2 * B + e) * 2 ^ s + K = B * 2 ^ (s + 1) + (e * 2 ^ s + K) by rw [pow_succ]; ring,
        Exact.stages, Exact.stage_block _ _ s _ B K e hK he, e3]
    rw [hst]
    -- the operands
    have hB0 : 2 * B < 2 ^ (d + s + 1 - s) := by rw [e2, pow_succ]; omega
    have hB1 : 2 * B + 1 < 2 ^ (d + s + 1 - s) := by rw [e2, pow_succ]; omega
    obtain ⟨fu0, fu1, hu⟩ := ih (by omega) (2 * B) hB0 K hK
    obtain ⟨fv0, fv1, hv⟩ := ih (by omega) (2 * B + 1) hB1 K hK
    have hmU := stages_norm_le (sig xs) (d + s + 1) s (by omega) (2 * B) hB0 K hK
    have hmV := stages_norm_le (sig xs) (d + s + 1) s (by omega) (2 * B + 1) hB1 K hK
    -- the factor
    have hKd : K * 2 ^ d < 2 ^ (d + s + 1) / 2 := by
      rw [show 2 ^ (d + s + 1) = 2 ^ (d + s) * 2 by ring, Nat.mul_div_cancel _ (by norm_num),
        pow_add, mul_comm (2 ^ d)]
      exact Nat.mul_lt_mul_of_pos_right hK (by positivity)
    obtain ⟨hc, hsn⟩ := table_approx_tight (d + s + 1) (K * 2 ^ d) hm hKd
    -- the masses
    have hms := mass_succ (sig xs) (d + s + 1) s B (by omega)
    have hmtot := mass_le (sig xs) (d + s + 1) d (s + 1) B (by omega)
    rw [Nat.div_eq_of_lt hB] at hmtot
    have hmU0 := mass_nonneg (sig xs) (d + s + 1) s (2 * B)
    have hmV0 := mass_nonneg (sig xs) (d + s + 1) s (2 * B + 1)
    have hr0 := relErr_nonneg s
    have ha0 := absErr_nonneg s
    have hr1 : relErr s ≤ 1 / 2 := by
      have := relErr_le s (by omega)
      have : (80 : ℝ) * s / 2 ^ 53 ≤ 1 / 2 := by
        have : (s : ℝ) ≤ 28 := by exact_mod_cast (show s ≤ 28 by omega)
        rw [div_le_iff₀ (by positivity)]; linarith
      linarith
    have ha1 := absErr_le s (by omega)
    set mU := mass (sig xs) (d + s + 1) s (2 * B)
    set mV := mass (sig xs) (d + s + 1) s (2 * B + 1)
    have hbig : mU + (relErr s * mU + absErr s) + (mV + (relErr s * mV + absErr s)) ≤ 2 ^ 1001 := by
      have : mU + mV ≤ 2 ^ 1000 := by rw [← hms]; exact hmtot.trans hM
      have h1 : relErr s * mU ≤ mU / 2 := by nlinarith
      have h2 : relErr s * mV ≤ mV / 2 := by nlinarith
      linarith
    have hd := factor_norm (δ := 22 / 2 ^ 53) hc hsn (by norm_num) (by norm_num)
    obtain ⟨f0, f1, herr⟩ := butterfly_of_norm _ _ _ _ _ _ _ _ _ _ _ mU mV e he fu0 fu1 fv0 fv1
      (hc.mono (by norm_num)) (hsn.mono (by norm_num)) (norm_twiddle _ _) hu hv hmU hmV hbig _ hd
    refine ⟨f0, f1, ?_⟩
    have hstep := step_bound (relErr s) (absErr s) mU mV _ hr0 ha0 hmU0 hmV0 herr
    rw [relErr_succ, hms]
    refine le_trans hstep ?_
    have := absErr_succ s
    linarith

/-- The transform proper of `2 ^ m` values `x_j = a_j + i b_j` of finite floats, `m ≤ 28`, with
`M = Σ_j (|a_j| + |b_j|) ≤ 2 ^ 1000`, has `2 · 2 ^ m` floats, and the pair `2 k`, `2 k + 1` is
finite and lies within `m (5 / 2 ^ 49) M + 2 ^ m / 2 ^ 1072` of the real and imaginary parts of
`X_k = Σ_j x_j e ^ (-2 π i j k / 2 ^ m)`. -/
theorem core_error (xs : Array Float) (m : ℕ) (hm : m ≤ 28)
    (hf : ∀ v ∈ xs, Finite v.toBits)
    (hM : ∑ j ∈ range (2 ^ m), (|value xs[2 * j]!.toBits| + |value xs[2 * j + 1]!.toBits|) ≤
      2 ^ 1000) :
    (core xs m).size = 2 * 2 ^ m ∧ ∀ k < 2 ^ m,
      FApprox (core xs m)[2 * k]!
        (∑ j ∈ range (2 ^ m), (value xs[2 * j]!.toBits * Real.cos (2 * Real.pi * j * k / 2 ^ m) +
          value xs[2 * j + 1]!.toBits * Real.sin (2 * Real.pi * j * k / 2 ^ m)))
        (m * (5 / 2 ^ 49) *
          ∑ j ∈ range (2 ^ m), (|value xs[2 * j]!.toBits| + |value xs[2 * j + 1]!.toBits|) +
          2 ^ m / 2 ^ 1072) ∧
      FApprox (core xs m)[2 * k + 1]!
        (∑ j ∈ range (2 ^ m), (value xs[2 * j + 1]!.toBits * Real.cos (2 * Real.pi * j * k / 2 ^ m) -
          value xs[2 * j]!.toBits * Real.sin (2 * Real.pi * j * k / 2 ^ m)))
        (m * (5 / 2 ^ 49) *
          ∑ j ∈ range (2 ^ m), (|value xs[2 * j]!.toBits| + |value xs[2 * j + 1]!.toBits|) +
          2 ^ m / 2 ^ 1072) := by
  have hmass := mass_total_le xs m
  unfold core
  refine ⟨by rw [bufs_size _ _ _ (by unfold copy; rw [build_size]) m, two_pow_toNat m (by omega)],
    fun k hk => ?_⟩
  obtain ⟨f0, f1, herr⟩ := stage_error xs m hm hf (hmass.trans hM) m le_rfl 0 (by simp) k hk
  simp only [zero_mul, zero_add] at f0 f1 herr
  have hX : Exact.stages (Exact.twiddle m) m (sig xs) m k = Exact.dft m (sig xs) k :=
    Exact.fft_eq_dft m (sig xs) k hk
  rw [hX] at herr
  have hb := final_bound m hm _ _ (mass_nonneg _ _ _ _) hmass
  have hre : (Exact.dft m (sig xs) k).re = ∑ j ∈ range (2 ^ m),
      (value xs[2 * j]!.toBits * Real.cos (2 * Real.pi * j * k / 2 ^ m) +
        value xs[2 * j + 1]!.toBits * Real.sin (2 * Real.pi * j * k / 2 ^ m)) := by
    rw [Exact.dft_re]; rfl
  have him : (Exact.dft m (sig xs) k).im = ∑ j ∈ range (2 ^ m),
      (value xs[2 * j + 1]!.toBits * Real.cos (2 * Real.pi * j * k / 2 ^ m) -
        value xs[2 * j]!.toBits * Real.sin (2 * Real.pi * j * k / 2 ^ m)) := by
    rw [Exact.dft_im]; rfl
  refine ⟨⟨f0, ?_⟩, ⟨f1, ?_⟩⟩
  · rw [← hre]
    exact (Complex.abs_re_le_norm _).trans (herr.trans hb)
  · rw [← him]
    exact (Complex.abs_im_le_norm _).trans (herr.trans hb)

theorem forall_mem_of_get (xs : Array Float) (h : ∀ i < xs.size, Finite xs[0 + i]!.toBits) :
    ∀ v ∈ xs, Finite v.toBits := by
  intro v hv
  obtain ⟨i, hi, rfl⟩ := Array.mem_iff_getElem.mp hv
  have := h i hi
  rwa [zero_add, getElem!_pos xs i hi] at this

/-- `massOk` accepts an array of `2 · 2 ^ m` finite floats, `m ≤ 28`, with
`Σ_j (|a_j| + |b_j|) ≤ 2 ^ 1000 - 2 ^ 981`. -/
theorem fft_accepts (xs : Array Float) (m : ℕ) (hsz : xs.size = 2 * 2 ^ m) (hm : m ≤ 28)
    (hf : ∀ v ∈ xs, Finite v.toBits)
    (hM : ∑ j ∈ range (2 ^ m), (|value xs[2 * j]!.toBits| + |value xs[2 * j + 1]!.toBits|) ≤
      2 ^ 1000 - 2 ^ 981) :
    massOk xs 0 xs.size.toUInt64 = true := by
  have hp : 2 ^ m ≤ 2 ^ 28 := Nat.pow_le_pow_right (by norm_num) hm
  have h := massOk_complete xs 0 xs.size (by omega) (by omega)
    (fun i _ => by rw [zero_add]; exact finite_get xs hf _) (by
      rw [hsz, mass_pairs]; simpa using hM)
  simpa [size_toUInt64 xs (by omega)] using h

/-- `fft` of an array of `2 · 2 ^ m` finite floats, `m ≤ 28`, with
`M = Σ_j (|a_j| + |b_j|) ≤ 2 ^ 1000 - 2 ^ 981`: the transform proper, with the bound of
`core_error`. -/
theorem fft_error_of (xs : Array Float) (m : ℕ) (hsz : xs.size = 2 * 2 ^ m) (hm : m ≤ 28)
    (hf : ∀ v ∈ xs, Finite v.toBits)
    (hM : ∑ j ∈ range (2 ^ m), (|value xs[2 * j]!.toBits| + |value xs[2 * j + 1]!.toBits|) ≤
      2 ^ 1000 - 2 ^ 981) :
    fft xs = core xs m ∧ (fft xs).size = 2 * 2 ^ m ∧ ∀ k < 2 ^ m,
      FApprox (fft xs)[2 * k]!
        (∑ j ∈ range (2 ^ m), (value xs[2 * j]!.toBits * Real.cos (2 * Real.pi * j * k / 2 ^ m) +
          value xs[2 * j + 1]!.toBits * Real.sin (2 * Real.pi * j * k / 2 ^ m)))
        (m * (5 / 2 ^ 49) *
          ∑ j ∈ range (2 ^ m), (|value xs[2 * j]!.toBits| + |value xs[2 * j + 1]!.toBits|) +
          2 ^ m / 2 ^ 1072) ∧
      FApprox (fft xs)[2 * k + 1]!
        (∑ j ∈ range (2 ^ m), (value xs[2 * j + 1]!.toBits * Real.cos (2 * Real.pi * j * k / 2 ^ m) -
          value xs[2 * j]!.toBits * Real.sin (2 * Real.pi * j * k / 2 ^ m)))
        (m * (5 / 2 ^ 49) *
          ∑ j ∈ range (2 ^ m), (|value xs[2 * j]!.toBits| + |value xs[2 * j + 1]!.toBits|) +
          2 ^ m / 2 ^ 1072) := by
  have he : fft xs = core xs m := fft_eq_bufs xs m hsz (by omega) (fft_accepts xs m hsz hm hf hM)
  rw [he]
  exact ⟨rfl, core_error xs m hm hf (hM.trans (by norm_num))⟩

/-- A nonempty result of `fft`, for an array of fewer than `2 ^ 30` floats, comes from `2 · 2 ^ m`
finite floats holding `x_j = a_j + i b_j` with `M = Σ_j (|a_j| + |b_j|) ≤ 2 ^ 1000`; it has
`2 · 2 ^ m` floats, and the pair `2 k`, `2 k + 1` is finite and lies within
`m (5 / 2 ^ 49) M + 2 ^ m / 2 ^ 1072` of the real and imaginary parts of
`X_k = Σ_j x_j e ^ (-2 π i j k / 2 ^ m)`. -/
theorem fft_error (xs : Array Float) (hs : xs.size < 2 ^ 30) (hne : fft xs ≠ #[]) :
    ∃ m : ℕ, xs.size = 2 * 2 ^ m ∧ (∀ v ∈ xs, Finite v.toBits) ∧
      ∑ j ∈ range (2 ^ m), (|value xs[2 * j]!.toBits| + |value xs[2 * j + 1]!.toBits|) ≤
        2 ^ 1000 ∧
      (fft xs).size = 2 * 2 ^ m ∧ ∀ k < 2 ^ m,
      FApprox (fft xs)[2 * k]!
        (∑ j ∈ range (2 ^ m), (value xs[2 * j]!.toBits * Real.cos (2 * Real.pi * j * k / 2 ^ m) +
          value xs[2 * j + 1]!.toBits * Real.sin (2 * Real.pi * j * k / 2 ^ m)))
        (m * (5 / 2 ^ 49) *
          ∑ j ∈ range (2 ^ m), (|value xs[2 * j]!.toBits| + |value xs[2 * j + 1]!.toBits|) +
          2 ^ m / 2 ^ 1072) ∧
      FApprox (fft xs)[2 * k + 1]!
        (∑ j ∈ range (2 ^ m), (value xs[2 * j + 1]!.toBits * Real.cos (2 * Real.pi * j * k / 2 ^ m) -
          value xs[2 * j]!.toBits * Real.sin (2 * Real.pi * j * k / 2 ^ m)))
        (m * (5 / 2 ^ 49) *
          ∑ j ∈ range (2 ^ m), (|value xs[2 * j]!.toBits| + |value xs[2 * j + 1]!.toBits|) +
          2 ^ m / 2 ^ 1072) := by
  obtain ⟨⟨m, hsz⟩, hok⟩ := fftWith_nonempty _ _ xs (by omega) hne
  have hm : m ≤ 28 := by
    by_contra hm
    have : 2 ^ 29 ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  have hok' : massOk xs (UInt64.ofNat 0) (UInt64.ofNat xs.size) = true := by
    simpa [size_toUInt64 xs (by omega)] using hok
  obtain ⟨hfin, hmass⟩ := massOk_sound xs 0 xs.size (by omega) (by omega) hok'
  have hf : ∀ v ∈ xs, Finite v.toBits := forall_mem_of_get xs hfin
  have hM : ∑ j ∈ range (2 ^ m), (|value xs[2 * j]!.toBits| + |value xs[2 * j + 1]!.toBits|) ≤
      2 ^ 1000 := by
    rw [hsz, mass_pairs] at hmass; simpa using hmass
  have he : fft xs = core xs m := fft_eq_bufs xs m hsz (by omega) hok
  refine ⟨m, hsz, hf, hM, ?_⟩
  rw [he]
  exact core_error xs m hm hf hM

#print axioms stage_error
#print axioms final_bound_tight
#print axioms fft_error

end Library.Numerics.Fourier.Fft
