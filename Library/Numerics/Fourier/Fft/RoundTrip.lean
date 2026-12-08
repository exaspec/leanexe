module

public import Library.Numerics.Fourier.Fft.Inverse

@[expose] public section

/-!
The round trip `ifft (fft xs)` in binary64.  `fft_error_of` states that the floats of `fft xs` lie
within `E = m (5 / 2 ^ 49) M + 2 ^ m / 2 ^ 1072` of the parts of the exact transform `X`, whose
parts have magnitude at most `M`, so the result of `fft` has mass at most `2 ^ (m + 1) (M + E)`.
The premise `M ≤ 2 ^ 970` implies that this mass lies below `2 ^ 1000 - 2 ^ 981`, under which
`ifft` accepts (`ifft_error_of`).  The exact inverse of `X` is the signal (`Exact.idft_dft`), and
the errors `E` of the inverse's operands change it by at most `2 E`, so `ifft_fft_error` bounds each
float of the round trip by `(m (5 / 2 ^ 47) + 2 ^ -50) M + 2 ^ m / 2 ^ 1069` from the float of `xs`
at the same index.
-/

namespace Library.Numerics.Fourier.Fft

open CodeLib.IEEE64 (value Finite)
open LeanExe.ProofKit.F64Approx Finset

set_option exponentiation.threshold 4096

/-- `|Σ_j (a_j f_j + b_j g_j)| ≤ Σ_j (|a_j| + |b_j|)` for `|f_j|, |g_j| ≤ 1`. -/
theorem abs_sum_le_mass (N : ℕ) (a b f g : ℕ → ℝ) (hf : ∀ j, |f j| ≤ 1) (hg : ∀ j, |g j| ≤ 1) :
    |∑ j ∈ range N, (a j * f j + b j * g j)| ≤ ∑ j ∈ range N, (|a j| + |b j|) := by
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ => ?_)
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul]
  have := mul_le_mul_of_nonneg_left (hf j) (abs_nonneg (a j))
  have := mul_le_mul_of_nonneg_left (hg j) (abs_nonneg (b j))
  linarith

/-- The arithmetic of the round trip's bound. -/
theorem roundtrip_bound (m : ℕ) (hm : m ≤ 28) (M : ℝ) (hM : 0 ≤ M) :
    (m * (5 / 2 ^ 49) + 1 / 2 ^ 52) * (2 * (M + (m * (5 / 2 ^ 49) * M + 2 ^ m / 2 ^ 1072))) +
        1 / 2 ^ 1071 + 2 * (m * (5 / 2 ^ 49) * M + 2 ^ m / 2 ^ 1072) ≤
      (m * (5 / 2 ^ 47) + 1 / 2 ^ 50) * M + 2 ^ m / 2 ^ 1069 := by
  have hm' : (m : ℝ) ≤ 28 := by exact_mod_cast hm
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hP : (1 : ℝ) ≤ 2 ^ m := one_le_pow₀ (by norm_num)
  have hP28 : (2 : ℝ) ^ m ≤ 2 ^ 28 := pow_le_pow_right₀ (by norm_num) hm
  set c := (m : ℝ) * (5 / 2 ^ 49) with hc
  have hc0 : 0 ≤ c := by positivity
  have hc1 : c ≤ 1 / 2 ^ 41 := by rw [hc]; nlinarith
  set P := (2 : ℝ) ^ m with hPd
  have e : (c + 1 / 2 ^ 52) * (2 * (M + (c * M + P / 2 ^ 1072))) + 1 / 2 ^ 1071 +
      2 * (c * M + P / 2 ^ 1072) =
      (4 * c + 2 / 2 ^ 52) * M + (2 * c + 2 / 2 ^ 52) * c * M +
        ((2 * (c + 1 / 2 ^ 52) + 2) * (P / 2 ^ 1072) + 1 / 2 ^ 1071) := by ring
  have e2 : (m * (5 / 2 ^ 47) + 1 / 2 ^ 50) * M + P / 2 ^ 1069 =
      (4 * c + 2 / 2 ^ 52) * M + (1 / 2 ^ 50 - 2 / 2 ^ 52) * M + P / 2 ^ 1069 := by
    rw [hc]; ring
  rw [e, e2]
  have h1 : (2 * c + 2 / 2 ^ 52) * c * M ≤ (1 / 2 ^ 50 - 2 / 2 ^ 52) * M := by
    apply mul_le_mul_of_nonneg_right _ hM
    nlinarith
  have h2 : (2 * (c + 1 / 2 ^ 52) + 2) * (P / 2 ^ 1072) + 1 / 2 ^ 1071 ≤ P / 2 ^ 1069 := by
    have : (2 * (c + 1 / 2 ^ 52) + 2) ≤ 3 := by nlinarith
    have hP0 : 0 ≤ P / 2 ^ 1072 := by positivity
    have : (2 * (c + 1 / 2 ^ 52) + 2) * (P / 2 ^ 1072) ≤ 3 * (P / 2 ^ 1072) :=
      mul_le_mul_of_nonneg_right this hP0
    have : (1 : ℝ) / 2 ^ 1071 ≤ 2 * (P / 2 ^ 1072) := by
      have : (1 : ℝ) / 2 ^ 1071 = 2 * (1 / 2 ^ 1072) := by norm_num
      rw [this]
      exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hP (by positivity)) (by norm_num)
    have : P / 2 ^ 1069 = 8 * (P / 2 ^ 1072) := by ring
    linarith
  exact add_le_add (add_le_add le_rfl h1) h2

/-- `ifft (fft xs)` for an array of `2 · 2 ^ m` finite floats, `m ≤ 28`, with
`M = Σ_j (|a_j| + |b_j|) ≤ 2 ^ 970` has `2 · 2 ^ m` floats, each finite and within
`(m (5 / 2 ^ 47) + 2 ^ -50) M + 2 ^ m / 2 ^ 1069` of the float of `xs` at its index. -/
theorem ifft_fft_error (xs : Array Float) (m : ℕ) (hsz : xs.size = 2 * 2 ^ m) (hm : m ≤ 28)
    (hf : ∀ v ∈ xs, Finite v.toBits)
    (hM : ∑ j ∈ range (2 ^ m), (|value xs[2 * j]!.toBits| + |value xs[2 * j + 1]!.toBits|) ≤
      2 ^ 970) :
    (ifft (fft xs)).size = 2 * 2 ^ m ∧ ∀ i < 2 * 2 ^ m,
      Finite (ifft (fft xs))[i]!.toBits ∧
      |value (ifft (fft xs))[i]!.toBits - value xs[i]!.toBits| ≤
        (m * (5 / 2 ^ 47) + 1 / 2 ^ 50) *
          (∑ j ∈ range (2 ^ m), (|value xs[2 * j]!.toBits| + |value xs[2 * j + 1]!.toBits|)) +
          2 ^ m / 2 ^ 1069 := by
  set M := ∑ j ∈ range (2 ^ m), (|value xs[2 * j]!.toBits| + |value xs[2 * j + 1]!.toBits|)
    with hMdef
  have hM0 : 0 ≤ M := sum_nonneg fun _ _ => by positivity
  set E := m * (5 / 2 ^ 49) * M + 2 ^ m / 2 ^ 1072 with hE
  have hm' : (m : ℝ) ≤ 28 := by exact_mod_cast hm
  have hP28 : (2 : ℝ) ^ m ≤ 2 ^ 28 := pow_le_pow_right₀ (by norm_num) hm
  have hE0 : 0 ≤ E := by positivity
  have hEM : E ≤ M / 2 ^ 40 + 1 := by
    have : (m : ℝ) * (5 / 2 ^ 49) ≤ 1 / 2 ^ 40 := by nlinarith
    have : (m : ℝ) * (5 / 2 ^ 49) * M ≤ M / 2 ^ 40 := by
      rw [div_eq_mul_one_div M]; nlinarith
    have : (2 : ℝ) ^ m / 2 ^ 1072 ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith [show (2 : ℝ) ^ 28 ≤ 2 ^ 1072 by norm_num]
    linarith
  obtain ⟨-, hYs, hY⟩ := fft_error_of xs m hsz hm hf (hM.trans (by norm_num))
  rw [← hMdef, ← hE] at hY
  set Y := fft xs with hYdef
  -- the exact parts of the transform
  set R : ℕ → ℝ := fun k => ∑ j ∈ range (2 ^ m), (value xs[2 * j]!.toBits *
    Real.cos (2 * Real.pi * j * k / 2 ^ m) +
    value xs[2 * j + 1]!.toBits * Real.sin (2 * Real.pi * j * k / 2 ^ m)) with hR
  set I : ℕ → ℝ := fun k => ∑ j ∈ range (2 ^ m), (value xs[2 * j + 1]!.toBits *
    Real.cos (2 * Real.pi * j * k / 2 ^ m) -
    value xs[2 * j]!.toBits * Real.sin (2 * Real.pi * j * k / 2 ^ m)) with hI
  have hRM : ∀ k, |R k| ≤ M := fun k =>
    abs_sum_le_mass _ _ _ _ _ (fun _ => Real.abs_cos_le_one _) (fun _ => Real.abs_sin_le_one _)
  have hIM : ∀ k, |I k| ≤ M := by
    intro k
    have := abs_sum_le_mass (2 ^ m) (fun j => value xs[2 * j + 1]!.toBits)
      (fun j => value xs[2 * j]!.toBits) (fun j => Real.cos (2 * Real.pi * j * k / 2 ^ m))
      (fun j => -Real.sin (2 * Real.pi * j * k / 2 ^ m)) (fun _ => Real.abs_cos_le_one _)
      (fun _ => by rw [abs_neg]; exact Real.abs_sin_le_one _)
    simp only [mul_neg, ← sub_eq_add_neg] at this
    rw [show ∑ j ∈ range (2 ^ m), (|value xs[2 * j + 1]!.toBits| + |value xs[2 * j]!.toBits|) = M
      from sum_congr rfl fun j _ => add_comm _ _] at this
    exact this
  -- the result of `fft` is finite with mass at most `2 ^ (m + 1) (M + E)`
  have hYf : ∀ v ∈ Y, Finite v.toBits := by
    intro v hv
    obtain ⟨i, hi, rfl⟩ := Array.mem_iff_getElem.mp hv
    rw [← getElem!_pos Y i hi]
    rw [hYs] at hi
    rcases Nat.even_or_odd i with ⟨k, hk⟩ | ⟨k, hk⟩
    · rw [show i = 2 * k by omega]; exact (hY k (by omega)).1.1
    · rw [hk]; exact (hY k (by omega)).2.1
  have hMY : ∑ k ∈ range (2 ^ m), (|value Y[2 * k]!.toBits| + |value Y[2 * k + 1]!.toBits|) ≤
      2 ^ m * (2 * (M + E)) := by
    have : ∑ k ∈ range (2 ^ m), (|value Y[2 * k]!.toBits| + |value Y[2 * k + 1]!.toBits|) ≤
        ∑ k ∈ range (2 ^ m), (2 * (M + E)) := by
      refine sum_le_sum fun k hk => ?_
      have h1 := (hY k (mem_range.mp hk)).1.abs_le (hRM k)
      have h2 := (hY k (mem_range.mp hk)).2.abs_le (hIM k)
      linarith
    rw [sum_const, card_range, nsmul_eq_mul] at this
    push_cast at this
    exact this
  have hMY' : ∑ k ∈ range (2 ^ m), (|value Y[2 * k]!.toBits| + |value Y[2 * k + 1]!.toBits|) ≤
      2 ^ 1000 - 2 ^ 981 := by
    refine hMY.trans ?_
    have hME : M + E ≤ 2 ^ 970 + (2 ^ 930 + 1) := by
      have : M / 2 ^ 40 ≤ 2 ^ 970 / 2 ^ 40 := div_le_div_of_nonneg_right hM (by positivity)
      have : (2 : ℝ) ^ 970 / 2 ^ 40 = 2 ^ 930 := by norm_num
      linarith
    have : (2 : ℝ) ^ m * (2 * (M + E)) ≤ 2 ^ 28 * (2 * (2 ^ 970 + (2 ^ 930 + 1))) := by
      apply mul_le_mul hP28 _ (by positivity) (by positivity)
      linarith
    have : (2 : ℝ) ^ 28 * (2 * (2 ^ 970 + (2 ^ 930 + 1))) ≤ 2 ^ 1000 - 2 ^ 981 := by norm_num
    linarith
  obtain ⟨hZs, hZ⟩ := ifft_error_of Y m hYs hm hYf hMY'
  refine ⟨hZs, fun i hi => ?_⟩
  -- the exact inversion
  have hinv : ∀ l : ℕ, l < 2 ^ m →
      (∑ k ∈ range (2 ^ m), (R k * Real.cos (2 * Real.pi * k * l / 2 ^ m) -
        I k * Real.sin (2 * Real.pi * k * l / 2 ^ m))) / 2 ^ m = value xs[2 * l]!.toBits ∧
      (∑ k ∈ range (2 ^ m), (R k * Real.sin (2 * Real.pi * k * l / 2 ^ m) +
        I k * Real.cos (2 * Real.pi * k * l / 2 ^ m))) / 2 ^ m = value xs[2 * l + 1]!.toBits := by
    intro l hl
    have h := Exact.idft_dft m (sig xs) l hl
    have hre := Exact.idft_re m (Exact.dft m (sig xs)) l
    have him := Exact.idft_im m (Exact.dft m (sig xs)) l
    have hRk : ∀ k, (Exact.dft m (sig xs) k).re = R k := fun k => by rw [Exact.dft_re]; rfl
    have hIk : ∀ k, (Exact.dft m (sig xs) k).im = I k := fun k => by rw [Exact.dft_im]; rfl
    simp only [hRk, hIk] at hre him
    rw [h] at hre him
    exact ⟨hre.symm, him.symm⟩
  have hdiff : ∀ _l : ℕ, ∀ (f g : ℕ → ℝ), (∀ k, |f k| ≤ 1) → (∀ k, |g k| ≤ 1) →
      ∀ (u v U V : ℕ → ℝ), (∀ k : ℕ, k < 2 ^ m → |u k - U k| ≤ E) →
        (∀ k : ℕ, k < 2 ^ m → |v k - V k| ≤ E) →
      |(∑ k ∈ range (2 ^ m), (u k * f k + v k * g k)) / 2 ^ m -
        (∑ k ∈ range (2 ^ m), (U k * f k + V k * g k)) / 2 ^ m| ≤ 2 * E := by
    intro _ f g hf' hg' u v U V hu hv
    rw [← sub_div, ← sum_sub_distrib, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ m),
      div_le_iff₀ (by positivity)]
    have := abs_sum_le_mass (2 ^ m) (fun k => u k - U k) (fun k => v k - V k) f g hf' hg'
    have hs : ∑ k ∈ range (2 ^ m), (|u k - U k| + |v k - V k|) ≤ ∑ k ∈ range (2 ^ m), 2 * E :=
      sum_le_sum fun k hk => by
        linarith [hu k (mem_range.mp hk), hv k (mem_range.mp hk)]
    rw [sum_const, card_range, nsmul_eq_mul] at hs
    push_cast at hs
    calc |∑ k ∈ range (2 ^ m), (u k * f k + v k * g k - (U k * f k + V k * g k))|
        = |∑ k ∈ range (2 ^ m), ((u k - U k) * f k + (v k - V k) * g k)| := by
          congr 1; exact sum_congr rfl fun k _ => by ring
      _ ≤ 2 ^ m * (2 * E) := this.trans hs
      _ = 2 * E * 2 ^ m := by ring
  have hb := roundtrip_bound m hm M hM0
  rw [← hE] at hb
  have hE' : (m * (5 / 2 ^ 49) + 1 / 2 ^ 52) *
      (∑ k ∈ range (2 ^ m), (|value Y[2 * k]!.toBits| + |value Y[2 * k + 1]!.toBits|)) / 2 ^ m +
        1 / 2 ^ 1071 ≤ (m * (5 / 2 ^ 49) + 1 / 2 ^ 52) * (2 * (M + E)) + 1 / 2 ^ 1071 := by
    have h1 : (m * (5 / 2 ^ 49) + 1 / 2 ^ 52 : ℝ) *
        (∑ k ∈ range (2 ^ m), (|value Y[2 * k]!.toBits| + |value Y[2 * k + 1]!.toBits|)) ≤
        (m * (5 / 2 ^ 49) + 1 / 2 ^ 52) * (2 ^ m * (2 * (M + E))) :=
      mul_le_mul_of_nonneg_left hMY (by positivity)
    have h2 : (m * (5 / 2 ^ 49) + 1 / 2 ^ 52 : ℝ) * (2 ^ m * (2 * (M + E))) / 2 ^ m =
        (m * (5 / 2 ^ 49) + 1 / 2 ^ 52) * (2 * (M + E)) := by field_simp
    have h3 := div_le_div_of_nonneg_right h1 (by positivity : (0 : ℝ) ≤ 2 ^ m)
    linarith
  rcases Nat.even_or_odd i with ⟨l, hl⟩ | ⟨l, hl⟩
  · rw [show i = 2 * l by omega]
    have hl' : l < 2 ^ m := by omega
    obtain ⟨hZr, -⟩ := hZ l hl'
    refine ⟨hZr.1, ?_⟩
    have hd := hdiff l (fun k => Real.cos (2 * Real.pi * k * l / 2 ^ m))
      (fun k => -Real.sin (2 * Real.pi * k * l / 2 ^ m)) (fun _ => Real.abs_cos_le_one _)
      (fun _ => by rw [abs_neg]; exact Real.abs_sin_le_one _)
      (fun k => value Y[2 * k]!.toBits) (fun k => value Y[2 * k + 1]!.toBits) R I
      (fun k hk => (hY k hk).1.2) (fun k hk => (hY k hk).2.2)
    simp only [mul_neg, ← sub_eq_add_neg] at hd
    rw [(hinv l hl').1] at hd
    have := hZr.2
    calc |value (ifft Y)[2 * l]!.toBits - value xs[2 * l]!.toBits|
        ≤ |value (ifft Y)[2 * l]!.toBits - (∑ k ∈ range (2 ^ m),
            (value Y[2 * k]!.toBits * Real.cos (2 * Real.pi * k * l / 2 ^ m) -
              value Y[2 * k + 1]!.toBits * Real.sin (2 * Real.pi * k * l / 2 ^ m))) / 2 ^ m| +
          |(∑ k ∈ range (2 ^ m),
            (value Y[2 * k]!.toBits * Real.cos (2 * Real.pi * k * l / 2 ^ m) -
              value Y[2 * k + 1]!.toBits * Real.sin (2 * Real.pi * k * l / 2 ^ m))) / 2 ^ m -
            value xs[2 * l]!.toBits| := abs_sub_le _ _ _
      _ ≤ _ := by linarith
  · rw [hl]
    have hl' : l < 2 ^ m := by omega
    obtain ⟨-, hZi⟩ := hZ l hl'
    refine ⟨hZi.1, ?_⟩
    have hd := hdiff l (fun k => Real.sin (2 * Real.pi * k * l / 2 ^ m))
      (fun k => Real.cos (2 * Real.pi * k * l / 2 ^ m)) (fun _ => Real.abs_sin_le_one _)
      (fun _ => Real.abs_cos_le_one _)
      (fun k => value Y[2 * k]!.toBits) (fun k => value Y[2 * k + 1]!.toBits) R I
      (fun k hk => (hY k hk).1.2) (fun k hk => (hY k hk).2.2)
    rw [(hinv l hl').2] at hd
    have := hZi.2
    calc |value (ifft Y)[2 * l + 1]!.toBits - value xs[2 * l + 1]!.toBits|
        ≤ |value (ifft Y)[2 * l + 1]!.toBits - (∑ k ∈ range (2 ^ m),
            (value Y[2 * k]!.toBits * Real.sin (2 * Real.pi * k * l / 2 ^ m) +
              value Y[2 * k + 1]!.toBits * Real.cos (2 * Real.pi * k * l / 2 ^ m))) / 2 ^ m| +
          |(∑ k ∈ range (2 ^ m),
            (value Y[2 * k]!.toBits * Real.sin (2 * Real.pi * k * l / 2 ^ m) +
              value Y[2 * k + 1]!.toBits * Real.cos (2 * Real.pi * k * l / 2 ^ m))) / 2 ^ m -
            value xs[2 * l + 1]!.toBits| := abs_sub_le _ _ _
      _ ≤ _ := by linarith

end Library.Numerics.Fourier.Fft
