module

public import Library.Numerics.Fourier.Fft.Schedule
public import Library.Numerics.Interval.Proof
public import Library.Numerics.Polynomial.Rounding
public import Library.Numerics.Reductions.Binary64
public import LeanExe.ProofKit.F64UpperWord

@[expose] public section

/-!
The test `massOk xs start len` of the transforms.  It sums `|x|` over `len` floats from left to right
in binary64 and accepts a finite sum at most `massLimit = 2 ^ 1000 - 2 ^ 980`.  A NaN or an infinity
among the floats makes the sum nonfinite (`Polynomial.Rounding.fadd_nonfinite`), and each rounded
sum of finite nonnegative terms lies within the factor `1 ± u` of the exact sum
(`Polynomial.Rounding.fadd_rel`), so the computed sum after `K` terms lies between `(1 - u) ^ K` and
`(1 + u) ^ K` times the exact one (`sum_sound`, `sum_complete`).  For `len < 2 ^ 30`, `massOk_sound`
states that an accepted range is finite with exact mass at most `2 ^ 1000`, the premise of the
error theorems, and `massOk_complete` that a finite range of exact mass at most `2 ^ 1000 - 2 ^ 981`
is accepted.
-/

namespace Library.Numerics.Fourier.Fft

open CodeLib.IEEE64 (value Finite)
open LeanExe.ProofKit Finset
open Library.Numerics.Polynomial.Rounding (fadd_rel fadd_nonfinite fadd_finite)
open Library.Numerics.Reductions.Binary64 (loop_eq_foldl)

set_option exponentiation.threshold 4096

/-! ### Magnitudes of floats -/

theorem abs_finite_iff (x : Float) : Finite x.abs.toBits ↔ Finite x.toBits := by
  rw [F64Bits.toBits_abs]
  obtain ⟨he, -, -⟩ := F64Sign.fields_abs x.toBits
  unfold CodeLib.IEEE64.Finite Wasm.IEEE64.isFinite
  rw [he]

theorem abs_value (x : Float) : value x.abs.toBits = |value x.toBits| := by
  rw [F64Bits.toBits_abs, F64UpperWord.value_abs]

theorem limit_bits : massLimit.toBits = 0x7E6FFFFE00000000 := by decide +kernel

theorem limit_value : Finite massLimit.toBits ∧ value massLimit.toBits = 2 ^ 1000 - 2 ^ 980 := by
  rw [limit_bits]
  refine ⟨by unfold CodeLib.IEEE64.Finite; decide, ?_⟩
  have : Wasm.IEEE64.scaledValue 0x7E6FFFFE00000000 = (2 ^ 1000 - 2 ^ 980) * 2 ^ 1074 := by
    decide +kernel
  rw [value, this]
  push_cast
  ring

theorem massOk_eq (xs : Array Float) (start len : UInt64) :
    massOk xs start len = (Library.Numerics.Bounds.finite (absSum xs start len) &&
      decide (absSum xs start len ≤ massLimit)) := rfl

theorem zero_float : Finite (0.0 : Float).toBits ∧ value (0.0 : Float).toBits = 0 :=
  Library.Numerics.Interval.zero_value

/-! ### The rounded sum -/

/-- The rounded sum of `|xs[start + i]|` for `i < K`. -/
def absFold (xs : Array Float) (start K : ℕ) : Float :=
  (List.range K).foldl (fun s i => s + Float.abs xs[start + i]!) 0.0

theorem absFold_succ (xs : Array Float) (start K : ℕ) :
    absFold xs start (K + 1) = absFold xs start K + Float.abs xs[start + K]! := by
  unfold absFold
  rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]

theorem absSum_eq (xs : Array Float) (start len : ℕ) (h : start + len < 2 ^ 64) :
    absSum xs (UInt64.ofNat start) (UInt64.ofNat len) = absFold xs start len := by
  unfold absSum absFold
  rw [loop_eq_foldl, toNat_ofNat_lt (by omega)]
  refine List.foldl_ext _ _ _ fun s i hi => ?_
  have hi' := List.mem_range.mp hi
  rw [UInt64.toNat_add, toNat_ofNat_lt (by omega), toNat_ofNat_lt (by omega),
    Nat.mod_eq_of_lt (by omega)]

/-- A finite rounded sum has finite terms and lies above `(1 - u) ^ K` times the exact sum. -/
theorem sum_sound (xs : Array Float) (start : ℕ) :
    ∀ K, Finite (absFold xs start K).toBits →
      (∀ i < K, Finite xs[start + i]!.toBits) ∧
      (1 - 1 / 2 ^ 53 : ℝ) ^ K * ∑ i ∈ range K, |value xs[start + i]!.toBits| ≤
        value (absFold xs start K).toBits := by
  intro K
  induction K with
  | zero =>
    intro _
    refine ⟨fun i hi => absurd hi (by omega), ?_⟩
    simp [absFold, zero_float.2]
  | succ K ih =>
    intro hf
    rw [absFold_succ] at hf ⊢
    have hfK : Finite (absFold xs start K).toBits := by
      by_contra h; exact fadd_nonfinite (Or.inl h) hf
    have hfa : Finite (Float.abs xs[start + K]!).toBits := by
      by_contra h; exact fadd_nonfinite (Or.inr h) hf
    obtain ⟨hall, hlow⟩ := ih hfK
    refine ⟨fun i hi => ?_, ?_⟩
    · rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | rfl
      · exact hall i hi
      · exact (abs_finite_iff _).mp hfa
    · have hr := fadd_rel hfK hfa hf
      simp only [Library.Numerics.Polynomial.Rounding.v, Library.Numerics.Polynomial.Rounding.u,
        CodeLib.IEEE64.unitRoundoff64] at hr
      rw [abs_value] at hr
      rw [sum_range_succ]
      set P := ∑ i ∈ range K, |value xs[start + i]!.toBits|
      set S := value (absFold xs start K).toBits
      set t := |value xs[start + K]!.toBits|
      have ht : 0 ≤ t := abs_nonneg _
      have hP : 0 ≤ P := sum_nonneg fun _ _ => abs_nonneg _
      have hq0 : (0 : ℝ) ≤ (1 - 1 / 2 ^ 53) ^ K := pow_nonneg (by norm_num) K
      have hq1 : (1 - 1 / 2 ^ 53 : ℝ) ^ K ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      have hS : 0 ≤ S := le_trans (mul_nonneg hq0 hP) hlow
      rw [abs_of_nonneg (show (0 : ℝ) ≤ S + t by linarith)] at hr
      have hlo := (abs_le.mp hr).1
      rw [pow_succ]
      have h1 : (1 - 1 / 2 ^ 53 : ℝ) ^ K * (1 - 1 / 2 ^ 53) * (P + t) ≤
          (1 - 1 / 2 ^ 53) * (S + t) := by
        have : (1 - 1 / 2 ^ 53 : ℝ) ^ K * (P + t) ≤ S + t := by nlinarith
        nlinarith
      linarith

/-- Finite terms whose exact sum, times `(1 + u) ^ K`, stays below the overflow threshold give a
finite rounded sum below that product. -/
theorem sum_complete (xs : Array Float) (start : ℕ) :
    ∀ K, (∀ i < K, Finite xs[start + i]!.toBits) →
      (1 + 1 / 2 ^ 53 : ℝ) ^ K * ∑ i ∈ range K, |value xs[start + i]!.toBits| <
        2 ^ 1024 - 2 ^ 970 →
      Finite (absFold xs start K).toBits ∧
      value (absFold xs start K).toBits ≤
        (1 + 1 / 2 ^ 53 : ℝ) ^ K * ∑ i ∈ range K, |value xs[start + i]!.toBits| := by
  intro K
  induction K with
  | zero => intro _ _; simp [absFold, zero_float.1, zero_float.2]
  | succ K ih =>
    intro hall hlt
    set P := ∑ i ∈ range K, |value xs[start + i]!.toBits|
    set t := |value xs[start + K]!.toBits|
    have ht : 0 ≤ t := abs_nonneg _
    have hP : 0 ≤ P := sum_nonneg fun _ _ => abs_nonneg _
    have hq1 : (1 : ℝ) ≤ (1 + 1 / 2 ^ 53) ^ K := one_le_pow₀ (by norm_num)
    rw [sum_range_succ, pow_succ] at hlt
    have hK : (1 + 1 / 2 ^ 53 : ℝ) ^ K * P < 2 ^ 1024 - 2 ^ 970 := by nlinarith
    obtain ⟨hfK, hup⟩ := ih (fun i hi => hall i (by omega)) hK
    have hS0 := le_trans (mul_nonneg (pow_nonneg (by norm_num) K) hP)
      (sum_sound xs start K hfK).2
    have hfx := hall K (by omega)
    have hfa : Finite (Float.abs xs[start + K]!).toBits := (abs_finite_iff _).mpr hfx
    have hva : value (Float.abs xs[start + K]!).toBits = t := abs_value _
    have hsum : |value (absFold xs start K).toBits + value (Float.abs xs[start + K]!).toBits| <
        2 ^ 1024 - 2 ^ 970 := by
      rw [hva, abs_of_nonneg (by linarith)]
      nlinarith
    have hf := fadd_finite hfK hfa hsum
    rw [absFold_succ]
    refine ⟨hf, ?_⟩
    have hr := fadd_rel hfK hfa hf
    simp only [Library.Numerics.Polynomial.Rounding.v, Library.Numerics.Polynomial.Rounding.u,
      CodeLib.IEEE64.unitRoundoff64] at hr
    rw [hva, abs_of_nonneg (show (0 : ℝ) ≤ value (absFold xs start K).toBits + t by linarith)] at hr
    have hhi := (abs_le.mp hr).2
    rw [sum_range_succ, pow_succ]
    nlinarith

/-! ### The test -/

/-- An accepted range of fewer than `2 ^ 30` floats is finite, with exact mass at most `2 ^ 1000`. -/
theorem massOk_sound (xs : Array Float) (start len : ℕ) (hlen : len < 2 ^ 30)
    (hs : start + len < 2 ^ 64) (h : massOk xs (UInt64.ofNat start) (UInt64.ofNat len) = true) :
    (∀ i < len, Finite xs[start + i]!.toBits) ∧
      ∑ i ∈ range len, |value xs[start + i]!.toBits| ≤ 2 ^ 1000 := by
  rw [massOk_eq, absSum_eq xs start len hs, Bool.and_eq_true] at h
  obtain ⟨hfin, hle'⟩ := h
  have hle := of_decide_eq_true hle'
  have hf : Finite (absFold xs start len).toBits := (Library.Numerics.Interval.finite_iff _).mp hfin
  rw [Library.Numerics.Interval.le_iff_value hf limit_value.1, limit_value.2] at hle
  obtain ⟨hall, hlow⟩ := sum_sound xs start len hf
  refine ⟨hall, ?_⟩
  have hb : (1 : ℝ) - len * (1 / 2 ^ 53) ≤ (1 - 1 / 2 ^ 53) ^ len := by
    have := one_add_mul_le_pow (show (-2 : ℝ) ≤ -(1 / 2 ^ 53) by norm_num) len
    simpa [sub_eq_add_neg] using this
  have hl : (len : ℝ) ≤ 2 ^ 30 := by exact_mod_cast hlen.le
  have hb' : (1 : ℝ) - 1 / 2 ^ 23 ≤ (1 - 1 / 2 ^ 53) ^ len := by
    have : (len : ℝ) * (1 / 2 ^ 53) ≤ 1 / 2 ^ 23 := by
      calc (len : ℝ) * (1 / 2 ^ 53) ≤ 2 ^ 30 * (1 / 2 ^ 53) := by gcongr
        _ = 1 / 2 ^ 23 := by norm_num
    linarith
  set P := ∑ i ∈ range len, |value xs[start + i]!.toBits|
  have hP : 0 ≤ P := sum_nonneg fun _ _ => abs_nonneg _
  have : (1 - 1 / 2 ^ 23 : ℝ) * P ≤ 2 ^ 1000 - 2 ^ 980 := by nlinarith
  nlinarith

/-- A finite range of fewer than `2 ^ 30` floats with exact mass at most `2 ^ 1000 - 2 ^ 981` is
accepted. -/
theorem massOk_complete (xs : Array Float) (start len : ℕ) (hlen : len < 2 ^ 30)
    (hs : start + len < 2 ^ 64) (hf : ∀ i < len, Finite xs[start + i]!.toBits)
    (hM : ∑ i ∈ range len, |value xs[start + i]!.toBits| ≤ 2 ^ 1000 - 2 ^ 981) :
    massOk xs (UInt64.ofNat start) (UInt64.ofNat len) = true := by
  set P := ∑ i ∈ range len, |value xs[start + i]!.toBits| with hPdef
  have hP : 0 ≤ P := sum_nonneg fun _ _ => abs_nonneg _
  have hl : (len : ℝ) < 2 ^ 30 := by exact_mod_cast hlen
  have hg := Library.Numerics.Reductions.SumError.gamma_pow 53 len (by
    linarith [show (2 : ℝ) ^ 30 < 2 ^ 53 by norm_num])
  have hq : (1 + 1 / 2 ^ 53 : ℝ) ^ len ≤ 1 + 1 / 2 ^ 22 := by
    have : (len : ℝ) / (2 ^ 53 - len) ≤ 1 / 2 ^ 22 := by
      rw [div_le_iff₀ (by linarith [show (2 : ℝ) ^ 30 < 2 ^ 53 by norm_num])]
      nlinarith
    linarith
  have hprod : (1 + 1 / 2 ^ 53 : ℝ) ^ len * P ≤ 2 ^ 1000 - 2 ^ 980 := by
    have h1 : (1 + 1 / 2 ^ 53 : ℝ) ^ len * P ≤ (1 + 1 / 2 ^ 22) * P :=
      mul_le_mul_of_nonneg_right hq hP
    have h2 : (1 + 1 / 2 ^ 22 : ℝ) * P ≤ (1 + 1 / 2 ^ 22) * (2 ^ 1000 - 2 ^ 981) :=
      mul_le_mul_of_nonneg_left hM (by norm_num)
    have h3 : (1 + 1 / 2 ^ 22 : ℝ) * (2 ^ 1000 - 2 ^ 981) ≤ 2 ^ 1000 - 2 ^ 980 := by norm_num
    linarith
  obtain ⟨hfin, hle⟩ := sum_complete xs start len hf (by
    have : (2 : ℝ) ^ 1000 - 2 ^ 980 < 2 ^ 1024 - 2 ^ 970 := by norm_num
    linarith)
  rw [massOk_eq, absSum_eq xs start len hs, Bool.and_eq_true]
  refine ⟨(Library.Numerics.Interval.finite_iff _).mpr hfin, decide_eq_true ?_⟩
  rw [Library.Numerics.Interval.le_iff_value hfin limit_value.1, limit_value.2]
  linarith

/-- The mass of `2 n` floats from `start` on, by pairs: `Σ_(j<n) (|x_2j| + |x_2j+1|)`. -/
theorem mass_pairs (xs : Array Float) (start n : ℕ) :
    ∑ i ∈ range (2 * n), |value xs[start + i]!.toBits| =
      ∑ j ∈ range n, (|value xs[start + 2 * j]!.toBits| + |value xs[start + 2 * j + 1]!.toBits|) := by
  rw [Exact.sum_range_two_mul]
  rfl

end Library.Numerics.Fourier.Fft
