module

public import TestSupport.FftVector.Invariant
public import LeanExe.ProofKit.F64RationalNormalize

@[expose] public section

/-! Splitting the binary64 computation into the even and odd samples. -/

namespace FftVector

open Library.Numerics.Fourier.Fft
open LeanExe.ProofKit Wasm.IEEE64

set_option exponentiation.threshold 1100

private theorem unsigned (n : Nat) (hn : n ≤ 2 ^ 53) :
    let w := (UInt64.ofNat n).toFloat.toBits
    exponent w ≠ 2047 ∧ sign w = false ∧ scaledMagnitude w = n * 2 ^ 1074 := by
  have cast : (UInt64.ofNat n).toNat = n := toNat_ofNat_lt (by omega)
  have grid : CodeLib.IEEE64.Finite (UInt64.ofNat n).toFloat.toBits ∧
      scaledValue (UInt64.ofNat n).toFloat.toBits = (n : Int) * 2 ^ 1074 := by
    rw [F64Convert.toBits_toFloat, convertI64U, fromInt, cast]
    exact F64GridExact.signed_grid_packing_exact (n : Int) 1074 (by simpa using hn) (by decide)
  obtain ⟨finite, value⟩ := grid
  refine ⟨by simpa [CodeLib.IEEE64.Finite, isFinite] using finite, ?_⟩
  rcases n.eq_zero_or_pos with rfl | pos
  · decide +kernel
  simp only [scaledValue] at value
  split at value
  · omega
  · exact ⟨Bool.eq_false_iff.mpr ‹¬ _›, by exact_mod_cast value⟩

private theorem ratio (i n : Nat) (hi : i ≤ 2 ^ 53) (hn : n ≤ 2 ^ 53) (pos : 0 < n) :
    ((UInt64.ofNat i).toFloat / (UInt64.ofNat n).toFloat).toBits =
      roundRationalMagnitude false (i * 2 ^ 1074) n := by
  obtain ⟨ei, si, mi⟩ := unsigned i hi
  obtain ⟨en, sn, mn⟩ := unsigned n hn
  rw [F64Bits.toBits_div]
  have pos' := Nat.mul_pos pos (pow_pos (by decide : 0 < (2 : Nat)) 1074)
  simp only [div, isNaN, isInfinite, si, sn, mi, mn, beq_eq_false_iff_ne.mpr ei,
    beq_eq_false_iff_ne.mpr en, beq_eq_false_iff_ne.mpr pos'.ne', Bool.false_and,
    Bool.false_or, Bool.false_eq_true, ↓reduceIte, bne_self_eq_false]
  rcases i.eq_zero_or_pos with rfl | ip
  · simp only [zero_mul, beq_self_eq_true, ↓reduceIte]
    rfl
  have nz := Nat.mul_pos ip (pow_pos (by decide : 0 < (2 : Nat)) 1074)
  rw [beq_eq_false_iff_ne.mpr nz.ne', ite_eq_right (by decide : ¬false = true)]
  exact F64RationalNormalize.rational_mul .positive (i * 2 ^ 1074) n (2 ^ 1074) pos
    (pow_pos (by decide) _)

theorem ratio_congr {i j n m : Nat} (hi : i ≤ 2 ^ 53) (hj : j ≤ 2 ^ 53)
    (hn : n ≤ 2 ^ 53) (hm : m ≤ 2 ^ 53) (np : 0 < n) (mp : 0 < m) (eq : i * m = j * n) :
    (UInt64.ofNat i).toFloat / (UInt64.ofNat n).toFloat =
      (UInt64.ofNat j).toFloat / (UInt64.ofNat m).toFloat := by
  suffices same : ∀ a b : Float, a.toBits = b.toBits → a = b by
    apply same
    rw [ratio i n hi hn np, ratio j m hj hm mp]
    exact F64RationalNormalize.rational_congr .positive (i * 2 ^ 1074) n (j * 2 ^ 1074) m
      np mp (by rw [Nat.mul_right_comm, eq, Nat.mul_right_comm])
  intro a b h
  simpa only [F64Bits.ofBits_toBits] using congrArg Float.ofBits h

theorem table_get {m k : Nat} (hm : m ≤ 28) (hk : k < 2 ^ m / 2) :
    (table m)[k]! = Library.Numerics.Fourier.twiddle (UInt64.ofNat (2 ^ m)) (UInt64.ofNat k) := by
  have small : 2 ^ m ≤ 2 ^ 28 := Nat.pow_le_pow_right (by decide) hm
  have hn : (UInt64.ofNat (2 ^ m)).toNat = 2 ^ m := toNat_ofNat_lt (by omega)
  exact LeanExe.Dialect.build_get (by rw [UInt64.toNat_div, hn]; exact hk)

theorem table_double {m k : Nat} (hm : m < 28) (hk : k < 2 ^ m / 2) :
    (table (m + 1))[2 * k]! = (table m)[k]! := by
  have small : 2 ^ m ≤ 2 ^ 28 := Nat.pow_le_pow_right (by decide) hm.le
  rw [table_get hm (by rw [pow_succ]; omega), table_get hm.le hk]
  unfold Library.Numerics.Fourier.twiddle Library.Numerics.Fourier.twiddleWith
  rw [ratio_congr (i := 2 * k) (j := k) (n := 2 ^ (m + 1)) (m := 2 ^ m)
    (by omega) (by omega) (by rw [pow_succ]; omega) (by omega)
    (by positivity) (by positivity) (by rw [pow_succ]; ring)]

def parity (xs : Array Float) (m lane : Nat) : Array Float :=
  Array.ofFn fun i : Fin (2 * 2 ^ m) => xs[2 * (2 * (i.val / 2) + lane) + i.val % 2]!

theorem parity_sample (xs : Array Float) (lane : Nat) {m i : Nat} (hi : i < 2 ^ m) :
    sample (parity xs m lane) i = sample xs (2 * i + lane) := by
  rw [sample, parity, getElem!_pos _ _ (by rw [Array.size_ofFn]; omega),
    getElem!_pos _ _ (by rw [Array.size_ofFn]; omega)]
  simp only [Array.getElem_ofFn, show 2 * i / 2 = i by omega, show (2 * i + 1) / 2 = i by omega,
    show 2 * i % 2 = 0 by omega, show (2 * i + 1) % 2 = 1 by omega, Nat.add_zero, sample]

private theorem point_shift (b j k d e lane : Nat) :
    point j b k e + lane * 2 ^ (d + j + 1) = point j (b + lane * 2 ^ d) k e := by
  simp only [point, pow_add]
  ring

theorem split_stage (xs : Array Float) {m lane j : Nat} (hm : m < 28) (hl : lane < 2)
    (hj : j ≤ m) (i : Nat) (hi : i < 2 ^ m) :
    stage (table (m + 1)) (m + 1) (copy xs (m + 1)) j (i + lane * 2 ^ m) =
      stage (table m) m (copy (parity xs m lane) m) j i := by
  induction j generalizing i with
  | zero =>
    have fit : i + lane * 2 ^ m < 2 ^ (m + 1) := by
      rw [pow_succ]
      interval_cases lane <;> simp <;> omega
    simp only [stage, bufs, sample_copy xs (by omega) fit, sample_copy _ (by omega) hi,
      Exact.bitrev_add_top m i lane hi hl, parity_sample _ _ (Exact.bitrev_lt m i)]
  | succ j ih =>
    obtain ⟨d, rfl⟩ : ∃ d, m = d + j + 1 := ⟨m - (j + 1), by omega⟩
    obtain ⟨b, hb, k, hk, e, he, rfl⟩ := point_cover hi
    have hb' : b + lane * 2 ^ d < 2 ^ (d + 1) := by
      rw [pow_succ]
      interval_cases lane <;> simp <;> omega
    have ht : d + j + 1 + 1 = d + 1 + j + 1 := by omega
    rw [point_shift, stage_next _ _ _ (by omega) ht hb' hk he,
      stage_next _ _ _ (by omega) rfl hb hk he,
      ← point_shift, ← point_shift, ih (by omega) _ (point_lt hb hk (by decide)),
      ih (by omega) _ (point_lt hb hk (by decide)),
      show k * 2 ^ (d + 1) = 2 * (k * 2 ^ d) by rw [pow_succ]; ring,
      table_double hm (phase_lt hk)]

theorem split_core (xs : Array Float) {m i e : Nat} (hm : m < 28) (hi : i < 2 ^ m)
    (he : e < 2) :
    sample (core xs (m + 1)) (i + e * 2 ^ m) =
      (if e = 0 then upper else lower) (sample (core (parity xs m 0) m) i)
        (sample (core (parity xs m 1) m) i) (table (m + 1))[i]! := by
  have f := stage_next (table (m + 1)) (m + 1) (copy xs (m + 1)) (by omega)
    (show m + 1 = 0 + m + 1 by omega) (b := 0) (by decide) hi he
  have pt : ∀ a, point m 0 i a = i + a * 2 ^ m := by intro; simp [point, Nat.add_comm]
  rw [pt, pt, pt, split_stage xs hm (by decide) le_rfl _ hi, split_stage xs hm (by decide) le_rfl _ hi,
    pow_zero, Nat.mul_one] at f
  exact f

end FftVector
