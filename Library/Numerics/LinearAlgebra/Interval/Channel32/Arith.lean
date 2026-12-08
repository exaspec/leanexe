module

public import Library.Numerics.LinearAlgebra.Interval.Channel32.Program
public import Library.Numerics.LinearAlgebra.Interval.Channel32.Spec
public import Library.Numerics.Reductions.Binary32

@[expose] public section

/-!
Binary32 facts for the channel contraction: each sum, difference, and product of finite floats
rounded to nearest within its relative error (`add_rel`, `sub_rel`, `mul_rel`), the exact value
of `abs`, comparisons as the order of values, the program's check `|x| ≤ 2^50` as `Small`, and the
values of the constants `zBound`, `tiny`, and `scale n`.
-/

namespace Library.Numerics.LinearAlgebra.Interval.Channel32

open CodeLib.IEEE32 (value Finite)
open LeanExe.ProofKit
open Library.Numerics.Reductions.Binary32 (add_relative mul_mixed)

set_option exponentiation.threshold 4096

theorem value_negate {x : UInt32} (hx : Finite x) :
    Finite (Wasm.IEEE32.negate x) ∧ value (Wasm.IEEE32.negate x) = -value x := by
  obtain ⟨h1, h2⟩ := CodeLib.IEEE32.negate_spec x hx
  refine ⟨h1, ?_⟩
  simp only [value, h2, Int.cast_neg, neg_div]

theorem add_rel {a b : Float32} (ha : Finite a.toBits) (hb : Finite b.toBits)
    (h : |v32 a + v32 b| < 2 ^ 127) :
    Finite (a + b).toBits ∧ |v32 (a + b) - (v32 a + v32 b)| ≤ |v32 a + v32 b| / 2 ^ 24 := by
  unfold v32
  rw [F32Bits.toBits_add]
  exact add_relative _ _ ha hb h

theorem sub_rel {a b : Float32} (ha : Finite a.toBits) (hb : Finite b.toBits)
    (h : |v32 a - v32 b| < 2 ^ 127) :
    Finite (a - b).toBits ∧ |v32 (a - b) - (v32 a - v32 b)| ≤ |v32 a - v32 b| / 2 ^ 24 := by
  unfold v32
  rw [F32Bits.toBits_sub]
  obtain ⟨hf, hv⟩ := value_negate hb
  have := add_relative a.toBits (Wasm.IEEE32.negate b.toBits) ha hf
    (by rw [hv, ← sub_eq_add_neg]; exact h)
  rw [hv, ← sub_eq_add_neg] at this
  exact this

theorem mul_rel {a b : Float32} (ha : Finite a.toBits) (hb : Finite b.toBits)
    (h : |v32 a * v32 b| < 2 ^ 126) :
    Finite (a * b).toBits ∧
      |v32 (a * b) - v32 a * v32 b| ≤ |v32 a * v32 b| / 2 ^ 24 + 1 / 2 ^ 150 := by
  unfold v32
  rw [F32Bits.toBits_mul]
  exact mul_mixed _ _ ha hb h

theorem abs_val {x : Float32} (hx : Finite x.toBits) :
    Finite x.abs.toBits ∧ v32 x.abs = |v32 x| := by
  unfold v32
  rw [F32Bits.toBits_abs]
  obtain ⟨h1, h2⟩ := CodeLib.IEEE32.abs_spec _ hx
  refine ⟨h1, ?_⟩
  simp only [value, h2, Int.cast_abs, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 149)]

theorem le_val {a b : Float32} (ha : Finite a.toBits) (hb : Finite b.toBits) :
    a ≤ b ↔ v32 a ≤ v32 b := by
  rw [F32Bits.le_iff]
  simp only [Wasm.IEEE32.le, CodeLib.IEEE32.not_nan_of_finite ha,
    CodeLib.IEEE32.not_nan_of_finite hb, Bool.or_false, Bool.false_eq_true, ite_false,
    decide_eq_true_eq, v32, value]
  rw [div_le_div_iff_of_pos_right (by positivity)]
  exact_mod_cast Iff.rfl

theorem zBound_bits : zBound.toBits = 1484783616 := by
  unfold zBound
  rw [F32Bits.toBits_ofBits]
  decide +kernel

theorem zBound_val : Finite zBound.toBits ∧ v32 zBound = 2 ^ 50 := by
  unfold v32
  rw [zBound_bits]
  refine ⟨by unfold CodeLib.IEEE32.Finite; decide +kernel, ?_⟩
  have : Wasm.IEEE32.scaledValue 1484783616 = 2 ^ 199 := by decide +kernel
  rw [value, this]
  norm_num

theorem tiny_val : Finite tiny.toBits ∧ v32 tiny = 1 / 2 ^ 125 := by
  have hb : tiny.toBits = 16777216 := by
    unfold tiny
    rw [F32Bits.toBits_ofBits]
    decide +kernel
  unfold v32
  rw [hb]
  refine ⟨by unfold CodeLib.IEEE32.Finite; decide +kernel, ?_⟩
  have : Wasm.IEEE32.scaledValue 16777216 = 2 ^ 24 := by decide +kernel
  rw [value, this]
  norm_num

theorem one_val : Finite (1.0 : Float32).toBits ∧ v32 1.0 = 1 := by
  have hb : (1.0 : Float32).toBits = 1065353216 := by decide +kernel
  unfold v32
  rw [hb]
  refine ⟨by unfold CodeLib.IEEE32.Finite; decide +kernel, ?_⟩
  have : Wasm.IEEE32.scaledValue 1065353216 = 2 ^ 149 := by decide +kernel
  rw [value, this]
  norm_num

/-- A word of exponent field 127, fraction `f`, and sign 0 denotes `1 + f / 2^23`. -/
theorem one_plus_val {w : UInt32} (he : Wasm.IEEE32.exponent w = 127)
    (hs : Wasm.IEEE32.sign w = false) :
    CodeLib.IEEE32.Finite w ∧ value w = 1 + (Wasm.IEEE32.fraction w : ℝ) / 2 ^ 23 := by
  refine ⟨by simp [CodeLib.IEEE32.Finite, Wasm.IEEE32.isFinite, he], ?_⟩
  unfold value Wasm.IEEE32.scaledValue Wasm.IEEE32.scaledMagnitude
  simp only [he, hs, Bool.false_eq_true, ite_false, beq_iff_eq, show (127 : ℕ) ≠ 0 by omega]
  push_cast
  field_simp
  ring

/-- The bits `1065353220 + n` for `n < 2^16` denote `1 + (n + 4) / 2^23`. -/
theorem base_val {n : UInt64} (hn : n.toNat < 2 ^ 16) :
    CodeLib.IEEE32.Finite (Float32.ofBits (1065353220 + n).toUInt32).toBits ∧
      v32 (Float32.ofBits (1065353220 + n).toUInt32) = 1 + ((n.toNat : ℝ) + 4) / 2 ^ 23 := by
  have hw : ((1065353220 + n).toUInt32).toNat = 1065353220 + n.toNat := by
    rw [UInt64.toNat_toUInt32, UInt64.toNat_add]
    have : (1065353220 : UInt64).toNat = 1065353220 := rfl
    rw [this, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  generalize (1065353220 + n).toUInt32 = w at hw ⊢
  have he : Wasm.IEEE32.exponent w = 127 := by
    unfold Wasm.IEEE32.exponent; rw [hw]; omega
  have hf : Wasm.IEEE32.fraction w = n.toNat + 4 := by
    unfold Wasm.IEEE32.fraction; rw [hw]; omega
  have hs : Wasm.IEEE32.sign w = false := by
    unfold Wasm.IEEE32.sign; rw [hw]; simp only [decide_eq_false_iff_not, not_le]; omega
  have hnan : Wasm.IEEE32.isNaN w = false := by
    simp [Wasm.IEEE32.isNaN, he]
  unfold v32
  rw [F32Bits.toBits_ofBits, hnan, ite_eq_right_of_eq_false _ _ (by decide)]
  obtain ⟨h1, h2⟩ := one_plus_val he hs
  refine ⟨h1, ?_⟩
  rw [h2, hf]
  push_cast
  ring

/-- `scale n` is within `(n + 4) / 2^23 · 2^-24` of `(n + 4) / 2^23`. -/
theorem scale_val {n : UInt64} (hn : n.toNat < 2 ^ 16) :
    CodeLib.IEEE32.Finite (scale n).toBits ∧
      |v32 (scale n) - ((n.toNat : ℝ) + 4) / 2 ^ 23| ≤ ((n.toNat : ℝ) + 4) / 2 ^ 23 / 2 ^ 24 := by
  obtain ⟨fb, vb⟩ := base_val hn
  obtain ⟨f1, v1⟩ := one_val
  have hq : 0 ≤ ((n.toNat : ℝ) + 4) / 2 ^ 23 := by positivity
  have hk : ((n.toNat : ℝ) + 4) / 2 ^ 23 < 2 ^ 127 := by
    have : (n.toNat : ℝ) < 2 ^ 16 := by exact_mod_cast hn
    rw [div_lt_iff₀ (by positivity)]
    nlinarith
  have hd : v32 (Float32.ofBits (1065353220 + n).toUInt32) - v32 1.0 =
      ((n.toNat : ℝ) + 4) / 2 ^ 23 := by rw [vb, v1]; ring
  obtain ⟨hf, he⟩ := sub_rel fb f1 (by rw [hd, abs_of_nonneg hq]; exact hk)
  rw [hd, abs_of_nonneg hq] at he
  exact ⟨hf, he⟩

/-- The program's check `|x| ≤ 2^50` holds exactly of `Small` floats. -/
theorem check_iff (x : Float32) : x.abs ≤ zBound ↔ Small x := by
  obtain ⟨fz, vz⟩ := zBound_val
  by_cases hx : Finite x.toBits
  · obtain ⟨fa, va⟩ := abs_val hx
    rw [le_val fa fz, va, vz]
    exact ⟨fun h => ⟨hx, h⟩, fun h => h.2⟩
  · refine ⟨fun h => ?_, fun h => absurd h.1 hx⟩
    exfalso
    rw [F32Bits.le_iff, F32Bits.toBits_abs, zBound_bits] at h
    obtain ⟨he, hf, hs⟩ := LeanExe.ProofKit.F32Sign.fields_abs x.toBits
    have h255 : Wasm.IEEE32.exponent x.toBits = 255 := by
      unfold CodeLib.IEEE32.Finite Wasm.IEEE32.isFinite at hx
      simpa using hx
    have hz : Wasm.IEEE32.scaledValue 1484783616 = 2 ^ 199 := by decide +kernel
    have hnz : Wasm.IEEE32.isNaN 1484783616 = false := by decide +kernel
    unfold Wasm.IEEE32.le at h
    rw [hnz, Bool.or_false, hz] at h
    by_cases hf0 : Wasm.IEEE32.fraction x.toBits = 0
    · have hn : Wasm.IEEE32.isNaN (Wasm.IEEE32.abs x.toBits) = false := by
        simp [Wasm.IEEE32.isNaN, he, hf, hf0]
      have hv : Wasm.IEEE32.scaledValue (Wasm.IEEE32.abs x.toBits) = 2 ^ 277 := by
        norm_num [Wasm.IEEE32.scaledValue, Wasm.IEEE32.scaledMagnitude, he, hf, hs, h255, hf0]
      rw [hn, hv] at h
      simp at h
    · have hn : Wasm.IEEE32.isNaN (Wasm.IEEE32.abs x.toBits) = true := by
        simp [Wasm.IEEE32.isNaN, he, hf, h255, hf0]
      rw [hn] at h
      simp at h

theorem maxF_bits : maxF.toBits = 2139095039 := by
  unfold maxF
  rw [F32Bits.toBits_ofBits]
  decide +kernel

/-- A finite binary32 magnitude is at most the largest finite one. -/
theorem scaledMagnitude_le {w : UInt32} (hw : CodeLib.IEEE32.Finite w) :
    Wasm.IEEE32.scaledMagnitude w ≤ 16777215 * 2 ^ 253 := by
  have he : Wasm.IEEE32.exponent w < 255 := by
    have := CodeLib.IEEE32.exponent_lt w
    unfold CodeLib.IEEE32.Finite Wasm.IEEE32.isFinite at hw
    have : Wasm.IEEE32.exponent w ≠ 255 := by simpa using hw
    omega
  have hf := CodeLib.IEEE32.fraction_lt w
  unfold Wasm.IEEE32.scaledMagnitude
  simp only []
  split_ifs with h0
  · have : (2 : ℕ) ^ 23 ≤ 16777215 * 2 ^ 253 := by norm_num
    omega
  · have hp : 2 ^ (Wasm.IEEE32.exponent w - 1) ≤ 2 ^ 253 :=
      Nat.pow_le_pow_right (by norm_num) (by omega)
    calc (2 ^ 23 + Wasm.IEEE32.fraction w) * 2 ^ (Wasm.IEEE32.exponent w - 1)
        ≤ 16777215 * 2 ^ 253 := Nat.mul_le_mul (by omega) hp

/-- The program's check `|x| ≤ maxF` holds exactly of finite floats. -/
theorem finite_iff (x : Float32) : x.abs ≤ maxF ↔ CodeLib.IEEE32.Finite x.toBits := by
  have hmb : Wasm.IEEE32.scaledValue 2139095039 = 16777215 * 2 ^ 253 := by decide +kernel
  have hmn : Wasm.IEEE32.isNaN 2139095039 = false := by decide +kernel
  rw [F32Bits.le_iff, F32Bits.toBits_abs, maxF_bits]
  unfold Wasm.IEEE32.le
  rw [hmn, Bool.or_false, hmb]
  obtain ⟨he, hf, hs⟩ := LeanExe.ProofKit.F32Sign.fields_abs x.toBits
  by_cases hx : CodeLib.IEEE32.Finite x.toBits
  · obtain ⟨fa, -⟩ := CodeLib.IEEE32.abs_spec _ hx
    have hn := CodeLib.IEEE32.not_nan_of_finite fa
    rw [hn]
    simp only [Bool.false_eq_true, ite_false, decide_eq_true_eq, hx, iff_true]
    have hm := scaledMagnitude_le fa
    unfold Wasm.IEEE32.scaledValue
    simp only [hs, Bool.false_eq_true, ite_false]
    exact_mod_cast hm
  · simp only [hx, iff_false]
    have h255 : Wasm.IEEE32.exponent x.toBits = 255 := by
      unfold CodeLib.IEEE32.Finite Wasm.IEEE32.isFinite at hx
      simpa using hx
    by_cases hf0 : Wasm.IEEE32.fraction x.toBits = 0
    · have hn : Wasm.IEEE32.isNaN (Wasm.IEEE32.abs x.toBits) = false := by
        simp [Wasm.IEEE32.isNaN, he, hf, hf0]
      have hv : Wasm.IEEE32.scaledValue (Wasm.IEEE32.abs x.toBits) = 2 ^ 277 := by
        norm_num [Wasm.IEEE32.scaledValue, Wasm.IEEE32.scaledMagnitude, he, hf, hs, h255, hf0]
      rw [hn, hv]
      simp
    · have hn : Wasm.IEEE32.isNaN (Wasm.IEEE32.abs x.toBits) = true := by
        simp [Wasm.IEEE32.isNaN, he, hf, h255, hf0]
      rw [hn]
      simp

end Library.Numerics.LinearAlgebra.Interval.Channel32
