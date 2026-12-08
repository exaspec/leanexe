module

public import Library.Numerics.Fourier.Fft.Error
public import Library.Numerics.Fourier.Fft.ExactInverse

@[expose] public section

/-!
The error of `ifft`.  `ifftWith` transforms the conjugate signal `conj xs` with `fftWith` and
divides each float of the result by `n`, negating the imaginary parts.  Since
`Σ_j conj(x_j) e ^ (-iθ) = conj(Σ_j x_j e ^ (iθ))`, `fft_error` on `conj xs`, whose mass is that of
`xs`, bounds the forward transform of the conjugate by `E = m (5 / 2 ^ 49) M + 2 ^ m / 2 ^ 1072`,
and the division by the exact `n = 2 ^ m` adds one rounding: `ifft_error` states the bound
`(m (5 / 2 ^ 49) + 2 ^ -52) M / 2 ^ m + 2 ^ -1071` against the parts of
`(1 / n) Σ_j x_j e ^ (2 π i j k / n)`.
-/

namespace Library.Numerics.Fourier.Fft

open CodeLib.IEEE64 (value Finite)
open LeanExe.ProofKit.F64Approx LeanExe.Dialect Finset
open Library.Numerics.Reductions.Binary64 (finite_get loop_eq_foldl toFloat_exact)

set_option exponentiation.threshold 4096

/-- The conjugate signal that `ifftWith` transforms. -/
def conj (xs : Array Float) : Array Float :=
  LeanExe.build xs.size.toUInt64 fun i => if i % 2 == 0 then xs[i.toNat]! else -xs[i.toNat]!

theorem conj_size (xs : Array Float) (hs : xs.size < 2 ^ 64) : (conj xs).size = xs.size := by
  rw [conj, build_size, size_toUInt64 xs hs]

theorem conj_get (xs : Array Float) (hs : xs.size < 2 ^ 64) (i : ℕ) (hi : i < xs.size) :
    (conj xs)[i]! = if i % 2 = 0 then xs[i]! else -xs[i]! := by
  rw [conj, build_get (by rw [size_toUInt64 xs hs]; exact hi), toNat_ofNat_lt (by omega)]
  have hm : (UInt64.ofNat i % 2).toNat = i % 2 := by
    rw [UInt64.toNat_mod, toNat_ofNat_lt (by omega)]; rfl
  by_cases h : i % 2 = 0
  · have : (UInt64.ofNat i % 2 == 0) = true := by
      rw [beq_iff_eq]; apply UInt64.toNat.inj; rw [hm, h]; rfl
    rw [this, ite_eq_left h]; rfl
  · have : (UInt64.ofNat i % 2 == 0) = false := by
      rw [Bool.eq_false_iff]; intro h'; rw [beq_iff_eq] at h'
      have := congrArg UInt64.toNat h'; rw [hm] at this; exact h this
    rw [this, ite_eq_right h]; rfl

/-- Negation of a finite float is finite and negates its value. -/
theorem neg_value (x : Float) (hx : Finite x.toBits) :
    Finite (-x).toBits ∧ value (-x).toBits = -value x.toBits := by
  have h := fapprox_neg (approx_self _ hx)
  refine ⟨h.1, ?_⟩
  have := h.2
  rw [abs_nonpos_iff, sub_eq_zero] at this
  exact this

theorem conj_finite (xs : Array Float) (hs : xs.size < 2 ^ 64) (hf : ∀ v ∈ xs, Finite v.toBits) :
    ∀ v ∈ conj xs, Finite v.toBits := by
  intro v hv
  obtain ⟨i, hi, rfl⟩ := Array.mem_iff_getElem.mp hv
  rw [← getElem!_pos (conj xs) i hi, conj_get xs hs i (by rw [conj_size xs hs] at hi; exact hi)]
  split
  · exact finite_get xs hf i
  · exact (neg_value _ (finite_get xs hf i)).1

/-- The parts of the conjugate signal: the real part, and the negated imaginary part. -/
theorem conj_values (xs : Array Float) (hs : xs.size < 2 ^ 64) (hf : ∀ v ∈ xs, Finite v.toBits)
    (j : ℕ) (hj : 2 * j + 1 < xs.size) :
    value (conj xs)[2 * j]!.toBits = value xs[2 * j]!.toBits ∧
      value (conj xs)[2 * j + 1]!.toBits = -value xs[2 * j + 1]!.toBits := by
  rw [conj_get xs hs _ (by omega), conj_get xs hs _ hj, ite_eq_left (by omega),
    ite_eq_right (by omega)]
  exact ⟨rfl, (neg_value _ (finite_get xs hf _)).2⟩

/-- A loop that replaces each element of `ys` by `g i` of it. -/
theorem loop_map (ys : Array Float) (g : UInt64 → Float → Float) (h : ys.size < 2 ^ 64) :
    (LeanExe.loop ys.size.toUInt64 ys fun i acc => acc.set! i.toNat (g i acc[i.toNat]!)).size =
      ys.size ∧
    ∀ j < ys.size,
      (LeanExe.loop ys.size.toUInt64 ys fun i acc => acc.set! i.toNat (g i acc[i.toNat]!))[j]! =
        g (UInt64.ofNat j) ys[j]! := by
  rw [loop_eq_foldl, size_toUInt64 ys h]
  suffices hK : ∀ K ≤ ys.size,
      ((List.range K).foldl (fun acc i => acc.set! (UInt64.ofNat i).toNat
        (g (UInt64.ofNat i) acc[(UInt64.ofNat i).toNat]!)) ys).size = ys.size ∧
      ∀ j < ys.size, ((List.range K).foldl (fun acc i => acc.set! (UInt64.ofNat i).toNat
        (g (UInt64.ofNat i) acc[(UInt64.ofNat i).toNat]!)) ys)[j]! =
        if j < K then g (UInt64.ofNat j) ys[j]! else ys[j]! by
    obtain ⟨hs, hg⟩ := hK ys.size le_rfl
    exact ⟨hs, fun j hj => by rw [hg j hj, ite_eq_left hj]⟩
  intro K
  induction K with
  | zero => intro _; simp
  | succ K ih =>
    intro hK
    obtain ⟨hs, hg⟩ := ih (by omega)
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
      toNat_ofNat_lt (by omega)]
    set acc := (List.range K).foldl (fun acc i => acc.set! (UInt64.ofNat i).toNat
      (g (UInt64.ofNat i) acc[(UInt64.ofNat i).toNat]!)) ys
    refine ⟨by simp [hs], fun j hj => ?_⟩
    rw [get_set acc K _ j (by rw [hs]; omega), hg K (by omega), ite_eq_right (lt_irrefl K)]
    by_cases hjK : j = K
    · rw [ite_eq_left hjK, ite_eq_left (show j < K + 1 by omega), hjK]
    · rw [ite_eq_right hjK, hg j hj]
      by_cases hjl : j < K
      · rw [ite_eq_left hjl, ite_eq_left (show j < K + 1 by omega)]
      · rw [ite_eq_right hjl, ite_eq_right (show ¬ j < K + 1 by omega)]

/-- `ifftWith`: the tests of `fftWith`, then the loop over the transform of the conjugate. -/
theorem ifftWith_eq (inv half : Array UInt64) (xs : Array Float) :
    ifftWith inv half xs =
      if ((xs.size.toUInt64 == 2 * (xs.size.toUInt64 / 2) &&
          (1 : UInt64) <<< levels (xs.size.toUInt64 / 2) == xs.size.toUInt64 / 2) &&
          massOk xs 0 xs.size.toUInt64) = true then
        LeanExe.loop (coreWith inv half (conj xs) (xs.size.toUInt64 / 2)
            (levels (xs.size.toUInt64 / 2))).size.toUInt64
          (coreWith inv half (conj xs) (xs.size.toUInt64 / 2) (levels (xs.size.toUInt64 / 2)))
          fun i acc => acc.set! i.toNat (if i % 2 == 0 then
            acc[i.toNat]! / (xs.size.toUInt64 / 2).toFloat
            else -acc[i.toNat]! / (xs.size.toUInt64 / 2).toFloat)
      else #[] := rfl

/-- For `2 · 2 ^ m` floats that `massOk` accepts, `ifftWith` is the loop over the transform of the
conjugate. -/
theorem ifftWith_accepted (inv half : Array UInt64) (xs : Array Float) (m : ℕ)
    (hsz : xs.size = 2 * 2 ^ m) (hm : m < 62) (hok : massOk xs 0 xs.size.toUInt64 = true) :
    ifftWith inv half xs =
      LeanExe.loop (coreWith inv half (conj xs) (UInt64.ofNat (2 ^ m)) (UInt64.ofNat m)).size.toUInt64
        (coreWith inv half (conj xs) (UInt64.ofNat (2 ^ m)) (UInt64.ofNat m))
        fun i acc => acc.set! i.toNat (if i % 2 == 0 then
          acc[i.toNat]! / (UInt64.ofNat (2 ^ m)).toFloat
          else -acc[i.toNat]! / (UInt64.ofNat (2 ^ m)).toFloat) := by
  have hp : 2 ^ m < 2 ^ 62 := Nat.pow_lt_pow_right (by norm_num) hm
  have hs : xs.size < 2 ^ 64 := by omega
  have hn : xs.size.toUInt64 / 2 = UInt64.ofNat (2 ^ m) := by
    apply UInt64.toNat.inj
    rw [half_size xs hs, toNat_ofNat_lt (by omega)]
    omega
  rw [ifftWith_eq, accepts xs m hsz hm, hok, Bool.true_and, ite_eq_left rfl, hn,
    levels_pow m (by omega)]

/-- An array whose length is not `2 · 2 ^ m` gives the empty array, which is all that the call then
allocates (`ifft_bound_reject`). -/
theorem ifftWith_reject (inv half : Array UInt64) (xs : Array Float) (hs : xs.size < 2 ^ 64)
    (h : ∀ m : ℕ, xs.size ≠ 2 * 2 ^ m) : ifftWith inv half xs = #[] := by
  rw [ifftWith_eq, rejects xs hs h, Bool.false_and]
  rfl

/-- An array that `massOk` rejects gives the empty array. -/
theorem ifftWith_reject_mass (inv half : Array UInt64) (xs : Array Float)
    (h : massOk xs 0 xs.size.toUInt64 = false) : ifftWith inv half xs = #[] := by
  rw [ifftWith_eq, h, Bool.and_false]
  rfl

/-- A nonempty result comes from an array of `2 · 2 ^ m` floats that `massOk` accepts. -/
theorem ifftWith_nonempty (inv half : Array UInt64) (xs : Array Float) (hs : xs.size < 2 ^ 64)
    (h : ifftWith inv half xs ≠ #[]) :
    (∃ m : ℕ, xs.size = 2 * 2 ^ m) ∧ massOk xs 0 xs.size.toUInt64 = true := by
  refine ⟨?_, ?_⟩
  · by_contra hc
    push Not at hc
    exact h (ifftWith_reject inv half xs hs hc)
  · by_contra hc
    exact h (ifftWith_reject_mass inv half xs (by simpa using hc))

/-- An array of `2 · 2 ^ m` floats that `massOk` accepts gives `2 · 2 ^ m` floats. -/
theorem ifftWith_size (inv half : Array UInt64) (xs : Array Float) (m : ℕ)
    (hsz : xs.size = 2 * 2 ^ m) (hm : m < 62) (hok : massOk xs 0 xs.size.toUInt64 = true) :
    (ifftWith inv half xs).size = 2 * 2 ^ m := by
  have hp : 2 ^ m < 2 ^ 62 := Nat.pow_lt_pow_right (by norm_num) hm
  have h2n : (2 * UInt64.ofNat (2 ^ m)).toNat = 2 * 2 ^ m := by
    rw [UInt64.toNat_mul, toNat_ofNat_lt (by omega)]
    simp only [UInt64.reduceToNat]
    omega
  have hc : (coreWith inv half (conj xs) (UInt64.ofNat (2 ^ m)) (UInt64.ofNat m)).size =
      2 * 2 ^ m := by
    rw [coreWith_eq inv half (conj xs) m hm, bufs_size _ _ _ (by rw [build_size]) m, h2n]
  obtain ⟨hl, -⟩ := loop_map (coreWith inv half (conj xs) (UInt64.ofNat (2 ^ m)) (UInt64.ofNat m))
    (fun i y => if i % 2 == 0 then y / (UInt64.ofNat (2 ^ m)).toFloat
      else -y / (UInt64.ofNat (2 ^ m)).toFloat) (by omega)
  rw [ifftWith_accepted inv half xs m hsz hm hok, hl, hc]

/-- The bound of `ifft_error` from that of the forward transform. -/
theorem inverse_bound (m : ℕ) (hm : m ≤ 28) (M : ℝ) (hM : 0 ≤ M) :
    (m * (5 / 2 ^ 49) * M + 2 ^ m / 2 ^ 1072) / 2 ^ m +
        (M + (m * (5 / 2 ^ 49) * M + 2 ^ m / 2 ^ 1072)) / 2 ^ m / 2 ^ 53 + 1 / 2 ^ 1075 ≤
      (m * (5 / 2 ^ 49) + 1 / 2 ^ 52) * M / 2 ^ m + 1 / 2 ^ 1071 := by
  have hP : (0 : ℝ) < 2 ^ m := by positivity
  have hm' : (m : ℝ) ≤ 28 := by exact_mod_cast hm
  set T := M / 2 ^ m with hT
  have hT0 : 0 ≤ T := by positivity
  have e : (m * (5 / 2 ^ 49) * M + 2 ^ m / 2 ^ 1072) / 2 ^ m +
      (M + (m * (5 / 2 ^ 49) * M + 2 ^ m / 2 ^ 1072)) / 2 ^ m / 2 ^ 53 + 1 / 2 ^ 1075 =
      m * (5 / 2 ^ 49) * T + T / 2 ^ 53 + m * (5 / 2 ^ 49) * T / 2 ^ 53 +
        (1 / 2 ^ 1072 + 1 / 2 ^ 1125 + 1 / 2 ^ 1075) := by
    rw [hT]; field_simp; ring
  have e2 : (m * (5 / 2 ^ 49) + 1 / 2 ^ 52) * M / 2 ^ m + 1 / 2 ^ 1071 =
      m * (5 / 2 ^ 49) * T + T / 2 ^ 52 + 1 / 2 ^ 1071 := by
    rw [hT]; field_simp
  rw [e, e2]
  have h1 : (m : ℝ) * (5 / 2 ^ 49) * T / 2 ^ 53 ≤ T / 2 ^ 53 := by
    apply div_le_div_of_nonneg_right _ (by positivity)
    have : (m : ℝ) * (5 / 2 ^ 49) ≤ 1 := by
      have : (28 : ℝ) * (5 / 2 ^ 49) ≤ 1 := by norm_num
      nlinarith
    nlinarith
  have h2 : (1 : ℝ) / 2 ^ 1072 + 1 / 2 ^ 1125 + 1 / 2 ^ 1075 ≤ 1 / 2 ^ 1071 := by norm_num
  have h3 : T / 2 ^ 53 + T / 2 ^ 53 = T / 2 ^ 52 := by ring
  linarith

/-- `ifft` of an array of `2 · 2 ^ m` finite floats, `m ≤ 28`, that `massOk` accepts, holding
`x_j = a_j + i b_j` with
`M = Σ_j (|a_j| + |b_j|) ≤ 2 ^ 1000`, has `2 · 2 ^ m` floats, and the pair `2 k`, `2 k + 1` is
finite and lies within `(m (5 / 2 ^ 49) + 2 ^ -52) M / 2 ^ m + 2 ^ -1071` of the real and imaginary
parts of `(1 / 2 ^ m) Σ_j x_j e ^ (2 π i j k / 2 ^ m)`. -/
theorem ifft_core_error (xs : Array Float) (m : ℕ) (hsz : xs.size = 2 * 2 ^ m) (hm : m ≤ 28)
    (hf : ∀ v ∈ xs, Finite v.toBits) (hok : massOk xs 0 xs.size.toUInt64 = true)
    (hM : ∑ j ∈ range (2 ^ m), (|value xs[2 * j]!.toBits| + |value xs[2 * j + 1]!.toBits|) ≤
      2 ^ 1000) :
    (ifft xs).size = 2 * 2 ^ m ∧ ∀ k < 2 ^ m,
      FApprox (ifft xs)[2 * k]!
        ((∑ j ∈ range (2 ^ m), (value xs[2 * j]!.toBits * Real.cos (2 * Real.pi * j * k / 2 ^ m) -
          value xs[2 * j + 1]!.toBits * Real.sin (2 * Real.pi * j * k / 2 ^ m))) / 2 ^ m)
        ((m * (5 / 2 ^ 49) + 1 / 2 ^ 52) *
          (∑ j ∈ range (2 ^ m), (|value xs[2 * j]!.toBits| + |value xs[2 * j + 1]!.toBits|)) /
            2 ^ m + 1 / 2 ^ 1071) ∧
      FApprox (ifft xs)[2 * k + 1]!
        ((∑ j ∈ range (2 ^ m), (value xs[2 * j]!.toBits * Real.sin (2 * Real.pi * j * k / 2 ^ m) +
          value xs[2 * j + 1]!.toBits * Real.cos (2 * Real.pi * j * k / 2 ^ m))) / 2 ^ m)
        ((m * (5 / 2 ^ 49) + 1 / 2 ^ 52) *
          (∑ j ∈ range (2 ^ m), (|value xs[2 * j]!.toBits| + |value xs[2 * j + 1]!.toBits|)) /
            2 ^ m + 1 / 2 ^ 1071) := by
  have hp : 2 ^ m ≤ 2 ^ 28 := Nat.pow_le_pow_right (by norm_num) hm
  have hs : xs.size < 2 ^ 64 := by omega
  set M := ∑ j ∈ range (2 ^ m), (|value xs[2 * j]!.toBits| + |value xs[2 * j + 1]!.toBits|)
    with hMdef
  have hM0 : 0 ≤ M := sum_nonneg fun _ _ => by positivity
  have hcs : (conj xs).size = 2 * 2 ^ m := by rw [conj_size xs hs, hsz]
  have hcv : ∀ j < 2 ^ m, value (conj xs)[2 * j]!.toBits = value xs[2 * j]!.toBits ∧
      value (conj xs)[2 * j + 1]!.toBits = -value xs[2 * j + 1]!.toBits := fun j hj =>
    conj_values xs hs hf j (by omega)
  have hcM : ∑ j ∈ range (2 ^ m),
      (|value (conj xs)[2 * j]!.toBits| + |value (conj xs)[2 * j + 1]!.toBits|) = M := by
    refine sum_congr rfl fun j hj => ?_
    obtain ⟨e0, e1⟩ := hcv j (mem_range.mp hj)
    rw [e0, e1, abs_neg]
  obtain ⟨hys, hY⟩ := core_error (conj xs) m hm (conj_finite xs hs hf) (by rw [hcM]; exact hM)
  rw [hcM] at hY
  have hfft : coreWith Library.Numerics.Float64.Trig.invPi Library.Numerics.Float64.Trig.halfPi
      (conj xs) (UInt64.ofNat (2 ^ m)) (UInt64.ofNat m) = core (conj xs) m := by
    rw [coreWith_eq _ _ _ m (by omega)]; rfl
  have hifft : ifft xs = ifftWith Library.Numerics.Float64.Trig.invPi
      Library.Numerics.Float64.Trig.halfPi xs := rfl
  obtain ⟨hls, hlg⟩ := loop_map (core (conj xs) m) (fun i y => if i % 2 == 0 then
      y / (UInt64.ofNat (2 ^ m)).toFloat
      else -y / (UInt64.ofNat (2 ^ m)).toFloat) (by omega)
  have hnf : FApprox (UInt64.ofNat (2 ^ m)).toFloat ((2 ^ m : ℕ) : ℝ) 0 := by
    have h1 : (UInt64.ofNat (2 ^ m)).toNat = 2 ^ m := toNat_ofNat_lt (by omega)
    have := toFloat_exact (UInt64.ofNat (2 ^ m)) (by rw [h1]; omega)
    rwa [h1] at this
  rw [hifft, ifftWith_accepted _ _ xs m hsz (by omega) hok, hfft]
  refine ⟨by rw [hls, hys], fun k hk => ?_⟩
  obtain ⟨hre, him⟩ := hY k hk
  have hpar : ∀ i : ℕ, i < 2 ^ 63 → (UInt64.ofNat i % 2 == 0) = decide (i % 2 = 0) := by
    intro i hi
    have hm2 : (UInt64.ofNat i % 2).toNat = i % 2 := by
      rw [UInt64.toNat_mod, toNat_ofNat_lt (by omega)]; rfl
    by_cases h : i % 2 = 0
    · rw [decide_eq_true h, beq_iff_eq]; apply UInt64.toNat.inj; rw [hm2, h]; rfl
    · rw [decide_eq_false h, Bool.eq_false_iff]; intro h'; rw [beq_iff_eq] at h'
      have := congrArg UInt64.toNat h'; rw [hm2] at this; exact h this
  rw [hlg (2 * k) (by rw [hys]; omega), hlg (2 * k + 1) (by rw [hys]; omega),
    hpar (2 * k) (by omega), hpar (2 * k + 1) (by omega)]
  simp only [show (2 * k) % 2 = 0 by omega, show ¬ (2 * k + 1) % 2 = 0 by omega,
    decide_true, decide_false, ite_true, Bool.false_eq_true, ite_false]
  -- the exact parts of the transform of the conjugate
  set E := m * (5 / 2 ^ 49) * M + 2 ^ m / 2 ^ 1072 with hE
  have hE0 : 0 ≤ E := by positivity
  have hSre : ∑ j ∈ range (2 ^ m), (value (conj xs)[2 * j]!.toBits *
        Real.cos (2 * Real.pi * j * k / 2 ^ m) +
      value (conj xs)[2 * j + 1]!.toBits * Real.sin (2 * Real.pi * j * k / 2 ^ m)) =
      ∑ j ∈ range (2 ^ m), (value xs[2 * j]!.toBits * Real.cos (2 * Real.pi * j * k / 2 ^ m) -
        value xs[2 * j + 1]!.toBits * Real.sin (2 * Real.pi * j * k / 2 ^ m)) := by
    refine sum_congr rfl fun j hj => ?_
    obtain ⟨e0, e1⟩ := hcv j (mem_range.mp hj)
    rw [e0, e1]; ring
  have hSim : ∑ j ∈ range (2 ^ m), (value (conj xs)[2 * j + 1]!.toBits *
        Real.cos (2 * Real.pi * j * k / 2 ^ m) -
      value (conj xs)[2 * j]!.toBits * Real.sin (2 * Real.pi * j * k / 2 ^ m)) =
      -∑ j ∈ range (2 ^ m), (value xs[2 * j]!.toBits * Real.sin (2 * Real.pi * j * k / 2 ^ m) +
        value xs[2 * j + 1]!.toBits * Real.cos (2 * Real.pi * j * k / 2 ^ m)) := by
    rw [← sum_neg_distrib]
    refine sum_congr rfl fun j hj => ?_
    obtain ⟨e0, e1⟩ := hcv j (mem_range.mp hj)
    rw [e0, e1]; ring
  rw [hSre] at hre
  rw [hSim] at him
  -- magnitudes of the exact sums
  have habs : ∀ (f g : ℕ → ℝ), (∀ j, |f j| ≤ 1) → (∀ j, |g j| ≤ 1) →
      |∑ j ∈ range (2 ^ m), (value xs[2 * j]!.toBits * f j + value xs[2 * j + 1]!.toBits * g j)|
        ≤ M := by
    intro f g hf' hg'
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ => ?_)
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul]
    have := mul_le_mul_of_nonneg_left (hf' j) (abs_nonneg (value xs[2 * j]!.toBits))
    have := mul_le_mul_of_nonneg_left (hg' j) (abs_nonneg (value xs[2 * j + 1]!.toBits))
    linarith
  have hre_abs : |∑ j ∈ range (2 ^ m), (value xs[2 * j]!.toBits *
      Real.cos (2 * Real.pi * j * k / 2 ^ m) -
      value xs[2 * j + 1]!.toBits * Real.sin (2 * Real.pi * j * k / 2 ^ m))| ≤ M := by
    have := habs (fun j => Real.cos (2 * Real.pi * j * k / 2 ^ m))
      (fun j => -Real.sin (2 * Real.pi * j * k / 2 ^ m)) (fun _ => Real.abs_cos_le_one _)
      (fun _ => by rw [abs_neg]; exact Real.abs_sin_le_one _)
    simpa [sub_eq_add_neg] using this
  have him_abs : |∑ j ∈ range (2 ^ m), (value xs[2 * j]!.toBits *
      Real.sin (2 * Real.pi * j * k / 2 ^ m) +
      value xs[2 * j + 1]!.toBits * Real.cos (2 * Real.pi * j * k / 2 ^ m))| ≤ M :=
    habs _ _ (fun _ => Real.abs_sin_le_one _) (fun _ => Real.abs_cos_le_one _)
  have hP : (0 : ℝ) < ((2 ^ m : ℕ) : ℝ) := by positivity
  have hPc : ((2 ^ m : ℕ) : ℝ) = 2 ^ m := by push_cast; ring
  have hBmax : (M + E) / ((2 ^ m : ℕ) : ℝ) < 2 ^ 1022 := by
    rw [div_lt_iff₀ hP]
    have : (1 : ℝ) ≤ ((2 ^ m : ℕ) : ℝ) := by exact_mod_cast Nat.one_le_two_pow
    have : E ≤ 2 ^ 1000 := by
      have hm' : (m : ℝ) ≤ 28 := by exact_mod_cast hm
      have : (2 : ℝ) ^ m ≤ 2 ^ 28 := pow_le_pow_right₀ (by norm_num) hm
      rw [hE]
      have : (m : ℝ) * (5 / 2 ^ 49) ≤ 1 := by nlinarith
      have : (m : ℝ) * (5 / 2 ^ 49) * M ≤ M := by nlinarith
      have : (2 : ℝ) ^ m / 2 ^ 1072 ≤ 1 := by
        rw [div_le_one (by positivity)]; linarith [show (2 : ℝ) ^ 28 ≤ 2 ^ 1072 by norm_num]
      nlinarith
    nlinarith
  have hb := inverse_bound m hm M hM0
  rw [← hE] at hb
  refine ⟨?_, ?_⟩
  · have hd := fapprox_div hre hnf M ((2 ^ m : ℕ) : ℝ) hre_abs (by rw [abs_of_pos hP]) hP
      ((M + E) / ((2 ^ m : ℕ) : ℝ)) (by rw [sub_zero]) hBmax
    rw [hPc] at hd
    refine hd.mono ?_
    simp only [mul_zero, zero_div, add_zero, sub_zero]
    linarith
  · have hn := fapprox_neg him
    rw [neg_neg] at hn
    have hd := fapprox_div hn hnf M ((2 ^ m : ℕ) : ℝ) him_abs (by rw [abs_of_pos hP]) hP
      ((M + E) / ((2 ^ m : ℕ) : ℝ)) (by rw [sub_zero]) hBmax
    rw [hPc] at hd
    refine hd.mono ?_
    simp only [mul_zero, zero_div, add_zero, sub_zero]
    linarith

/-- `ifft` of an array of `2 · 2 ^ m` finite floats, `m ≤ 28`, with
`Σ_j (|a_j| + |b_j|) ≤ 2 ^ 1000 - 2 ^ 981`: accepted, with the bound of `ifft_core_error`. -/
theorem ifft_error_of (xs : Array Float) (m : ℕ) (hsz : xs.size = 2 * 2 ^ m) (hm : m ≤ 28)
    (hf : ∀ v ∈ xs, Finite v.toBits)
    (hM : ∑ j ∈ range (2 ^ m), (|value xs[2 * j]!.toBits| + |value xs[2 * j + 1]!.toBits|) ≤
      2 ^ 1000 - 2 ^ 981) :
    (ifft xs).size = 2 * 2 ^ m ∧ ∀ k < 2 ^ m,
      FApprox (ifft xs)[2 * k]!
        ((∑ j ∈ range (2 ^ m), (value xs[2 * j]!.toBits * Real.cos (2 * Real.pi * j * k / 2 ^ m) -
          value xs[2 * j + 1]!.toBits * Real.sin (2 * Real.pi * j * k / 2 ^ m))) / 2 ^ m)
        ((m * (5 / 2 ^ 49) + 1 / 2 ^ 52) *
          (∑ j ∈ range (2 ^ m), (|value xs[2 * j]!.toBits| + |value xs[2 * j + 1]!.toBits|)) /
            2 ^ m + 1 / 2 ^ 1071) ∧
      FApprox (ifft xs)[2 * k + 1]!
        ((∑ j ∈ range (2 ^ m), (value xs[2 * j]!.toBits * Real.sin (2 * Real.pi * j * k / 2 ^ m) +
          value xs[2 * j + 1]!.toBits * Real.cos (2 * Real.pi * j * k / 2 ^ m))) / 2 ^ m)
        ((m * (5 / 2 ^ 49) + 1 / 2 ^ 52) *
          (∑ j ∈ range (2 ^ m), (|value xs[2 * j]!.toBits| + |value xs[2 * j + 1]!.toBits|)) /
            2 ^ m + 1 / 2 ^ 1071) :=
  ifft_core_error xs m hsz hm hf (fft_accepts xs m hsz hm hf hM) (hM.trans (by norm_num))

/-- A nonempty result of `ifft`, for an array of fewer than `2 ^ 30` floats, comes from `2 · 2 ^ m`
finite floats `x_j = a_j + i b_j` with `M = Σ_j (|a_j| + |b_j|) ≤ 2 ^ 1000`; it has `2 · 2 ^ m`
floats, and the pair `2 k`, `2 k + 1` is finite and lies within
`(m (5 / 2 ^ 49) + 2 ^ -52) M / 2 ^ m + 2 ^ -1071` of the real and imaginary parts of
`(1 / 2 ^ m) Σ_j x_j e ^ (2 π i j k / 2 ^ m)`. -/
theorem ifft_error (xs : Array Float) (hs : xs.size < 2 ^ 30) (hne : ifft xs ≠ #[]) :
    ∃ m : ℕ, xs.size = 2 * 2 ^ m ∧ (∀ v ∈ xs, Finite v.toBits) ∧
      ∑ j ∈ range (2 ^ m), (|value xs[2 * j]!.toBits| + |value xs[2 * j + 1]!.toBits|) ≤
        2 ^ 1000 ∧
      (ifft xs).size = 2 * 2 ^ m ∧ ∀ k < 2 ^ m,
      FApprox (ifft xs)[2 * k]!
        ((∑ j ∈ range (2 ^ m), (value xs[2 * j]!.toBits * Real.cos (2 * Real.pi * j * k / 2 ^ m) -
          value xs[2 * j + 1]!.toBits * Real.sin (2 * Real.pi * j * k / 2 ^ m))) / 2 ^ m)
        ((m * (5 / 2 ^ 49) + 1 / 2 ^ 52) *
          (∑ j ∈ range (2 ^ m), (|value xs[2 * j]!.toBits| + |value xs[2 * j + 1]!.toBits|)) /
            2 ^ m + 1 / 2 ^ 1071) ∧
      FApprox (ifft xs)[2 * k + 1]!
        ((∑ j ∈ range (2 ^ m), (value xs[2 * j]!.toBits * Real.sin (2 * Real.pi * j * k / 2 ^ m) +
          value xs[2 * j + 1]!.toBits * Real.cos (2 * Real.pi * j * k / 2 ^ m))) / 2 ^ m)
        ((m * (5 / 2 ^ 49) + 1 / 2 ^ 52) *
          (∑ j ∈ range (2 ^ m), (|value xs[2 * j]!.toBits| + |value xs[2 * j + 1]!.toBits|)) /
            2 ^ m + 1 / 2 ^ 1071) := by
  obtain ⟨⟨m, hsz⟩, hok⟩ := ifftWith_nonempty _ _ xs (by omega) hne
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
  exact ⟨m, hsz, hf, hM, ifft_core_error xs m hsz hm hf hok hM⟩

end Library.Numerics.Fourier.Fft
