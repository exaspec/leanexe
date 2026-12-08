module

public import Library.Numerics.LinearAlgebra.Inflated.Proof

@[expose] public section

/-!
Acceptance of the interval dot product by error inflation and the distance of its ends from the
exact ends.  An outward step from a finite word below `2^1023` stays finite
(`neighbors_finite_top`), so a product, sum, or difference at most `2^1022` in magnitude, rounded
and moved one step outward, is accepted and lies within `|x| 2^-51 + 2^-1073` of the exact value
`x` (`outMul_close_top`, `outAdd_close_top`, `outSub_close_top`).  Below the largest finite value
`2^1024 - 2^971` (`max_word_value`), both neighbors of a word are finite by `F64Order.abs_value_mono`
(`neighbors_finite_max`), so a sum at most `2^1024 - 2^972` in magnitude is accepted within the
same distance (`outAdd_close_max`), which the error-inflated affine map uses for large biases.  The
magnitude loop then stays
within `k (S_k 2^-49 + 2^-1071)` of `S_k` while `S_n ≤ 2^1021` (`magBound_close`), with the step
lemmas `step_sum_bound` and `step_dist` of the interval family; the error bound is at most
`(γ_n m + n 2^-1074)(1 + 2^-49) + m 2^-1072 + 2^-1071` for its argument `m`
(`budget_close`); and `end_arith` combines these with `selDot_err` into the distance of each end.
-/

namespace Library.Numerics.LinearAlgebra.Inflated

open Library.Numerics.Bounds Library.Numerics.Interval
open Library.Numerics.LinearAlgebra.Interval
open LeanExe.ProofKit LeanExe.ProofKit.F64Adjacent
open CodeLib.IEEE64 (value Finite)

set_option exponentiation.threshold 4096

/-! ### Outward steps up to the top binade -/

/-- Both neighbors of a word below `2^1023` in magnitude are finite. -/
theorem neighbors_finite_top {w : UInt64} (h : |value w| < 2 ^ 1023) :
    Finite (nextUp w) ∧ Finite (nextDown w) := by
  have he : Wasm.IEEE64.exponent w < 2046 := by
    have hb := F64PositiveSpacing.boundary_value 2046 (by norm_num) (by norm_num)
    have h' : |value w| < |value (F64ExponentBounds.boundary 2046)| := by
      rw [show F64ExponentBounds.boundary 2046 = UInt64.ofNat (2046 * 2 ^ 52) from rfl, hb,
        abs_of_pos (show (0 : ℝ) < 2 ^ (2046 + 51) / 2 ^ 1074 by positivity)]
      calc |value w| < 2 ^ 1023 := h
        _ ≤ (2 : ℝ) ^ (2046 + 51) / 2 ^ 1074 := by norm_num
    exact F64ExponentBounds.exponent_lt_of_magnitude_lt w 2046 (by norm_num) h'
  have hn := w.toNat_lt
  have he' : w.toNat / 2 ^ 52 % 2 ^ 11 < 2046 := he
  have hw2 : w.toNat % 2 ^ 63 < 2046 * 2 ^ 52 := by omega
  have h63 : (0x8000000000000000 : UInt64).toNat = 2 ^ 63 := rfl
  refine ⟨Library.Numerics.Polynomial.finite_of_abs _ ?_,
    Library.Numerics.Polynomial.finite_of_abs _ ?_⟩
  · unfold nextUp
    split_ifs with h1 h2
    · decide
    · rw [UInt64.toNat_add]
      have : w.toNat < 2 ^ 63 := UInt64.lt_iff_toNat_lt.mp h2
      simp only [UInt64.toNat_one]
      omega
    · have hne : w.toNat ≠ 2 ^ 63 := fun he => h1 (UInt64.toNat_inj.mp he)
      have : 2 ^ 63 ≤ w.toNat := by
        have : ¬w.toNat < 2 ^ 63 := fun h =>
          h2 (UInt64.lt_iff_toNat_lt.mpr (by rw [h63]; exact h))
        omega
      rw [word_pred_nat w (by omega)]
      omega
  · unfold nextDown
    split_ifs with h1 h2
    · decide
    · have hp : 0 < w.toNat := by
        rcases Nat.eq_zero_or_pos w.toNat with h | h
        · exact absurd (UInt64.toNat_inj.mp (by rw [h]; rfl)) h1
        · exact h
      have : w.toNat < 2 ^ 63 := by
        have := UInt64.lt_iff_toNat_lt.mp h2; rw [h63] at this; exact this
      rw [word_pred_nat w hp]
      omega
    · have : 2 ^ 63 ≤ w.toNat := by
        have : ¬w.toNat < 2 ^ 63 := fun h =>
          h2 (UInt64.lt_iff_toNat_lt.mpr (by rw [h63]; exact h))
        omega
      rw [word_succ_nat w (by omega)]
      omega

/-- An outward step from a finite word below `2^1023` in magnitude is finite and moves the value
by at most `|w| 2^-52 + 2^-1074`. -/
theorem neighbor_close_top (up : Bool) {w : UInt64} (hw : Finite w) (h : |value w| < 2 ^ 1023) :
    Finite (F64Outward.neighbor up w) ∧
      |value (F64Outward.neighbor up w) - value w| ≤ |value w| / 2 ^ 52 + 1 / 2 ^ 1074 := by
  obtain ⟨fu, fd⟩ := neighbors_finite_top h
  cases up
  · exact ⟨fd, Library.Numerics.Polynomial.nextDown_dist hw⟩
  · exact ⟨fu, Library.Numerics.Polynomial.nextUp_dist hw⟩

/-! ### Outward steps in the top binade -/

/-- The largest finite binary64 value, `2^1024 - 2^971`, the value of the word
`0x7FEFFFFFFFFFFFFF`. -/
theorem max_word_value : value 0x7FEFFFFFFFFFFFFF = 2 ^ 1024 - 2 ^ 971 := by
  rw [unsigned_word_value _ (by decide)]
  have h : F64Order.unsignedScaled (0x7FEFFFFFFFFFFFFF : UInt64).toNat = (2 ^ 53 - 1) * 2 ^ 2045 := by
    decide +kernel
  rw [h]
  norm_num

/-- Both neighbors of a word whose value lies below the largest finite value in magnitude are
finite: the word's magnitude bits lie below those of `0x7FEFFFFFFFFFFFFF` by
`F64Order.abs_value_mono`, so one step up or down keeps them below the infinities. -/
theorem neighbors_finite_max {w : UInt64} (h : |value w| < 2 ^ 1024 - 2 ^ 971) :
    Finite (nextUp w) ∧ Finite (nextDown w) := by
  have hb : w.toNat % 2 ^ 63 < 0x7FEFFFFFFFFFFFFF := by
    by_contra hc
    have hle : F64Order.absBits 0x7FEFFFFFFFFFFFFF ≤ F64Order.absBits w := by
      rw [UInt64.le_iff_toNat_le, F64Order.absBits_toNat, F64Order.absBits_toNat]
      have : (0x7FEFFFFFFFFFFFFF : UInt64).toNat % 2 ^ 63 = 0x7FEFFFFFFFFFFFFF := by decide
      omega
    have hm := F64Order.abs_value_mono _ _ hle
    rw [max_word_value, abs_of_pos (by norm_num)] at hm
    linarith
  have hn := w.toNat_lt
  have h63 : (0x8000000000000000 : UInt64).toNat = 2 ^ 63 := rfl
  refine ⟨Library.Numerics.Polynomial.finite_of_abs _ ?_,
    Library.Numerics.Polynomial.finite_of_abs _ ?_⟩
  · unfold nextUp
    split_ifs with h1 h2
    · decide
    · rw [UInt64.toNat_add]
      have : w.toNat < 2 ^ 63 := UInt64.lt_iff_toNat_lt.mp h2
      simp only [UInt64.toNat_one]
      omega
    · have hne : w.toNat ≠ 2 ^ 63 := fun he => h1 (UInt64.toNat_inj.mp he)
      have : 2 ^ 63 ≤ w.toNat := by
        have : ¬w.toNat < 2 ^ 63 := fun h =>
          h2 (UInt64.lt_iff_toNat_lt.mpr (by rw [h63]; exact h))
        omega
      rw [word_pred_nat w (by omega)]
      omega
  · unfold nextDown
    split_ifs with h1 h2
    · decide
    · have hp : 0 < w.toNat := by
        rcases Nat.eq_zero_or_pos w.toNat with h | h
        · exact absurd (UInt64.toNat_inj.mp (by rw [h]; rfl)) h1
        · exact h
      have : w.toNat < 2 ^ 63 := by
        have := UInt64.lt_iff_toNat_lt.mp h2; rw [h63] at this; exact this
      rw [word_pred_nat w hp]
      omega
    · have : 2 ^ 63 ≤ w.toNat := by
        have : ¬w.toNat < 2 ^ 63 := fun h =>
          h2 (UInt64.lt_iff_toNat_lt.mpr (by rw [h63]; exact h))
        omega
      rw [word_succ_nat w (by omega)]
      omega

/-- An outward step from a finite word below the largest finite value in magnitude is finite and
moves the value by at most `|w| 2^-52 + 2^-1074`. -/
theorem neighbor_close_max (up : Bool) {w : UInt64} (hw : Finite w)
    (h : |value w| < 2 ^ 1024 - 2 ^ 971) :
    Finite (F64Outward.neighbor up w) ∧
      |value (F64Outward.neighbor up w) - value w| ≤ |value w| / 2 ^ 52 + 1 / 2 ^ 1074 := by
  obtain ⟨fu, fd⟩ := neighbors_finite_max h
  cases up
  · exact ⟨fd, Library.Numerics.Polynomial.nextDown_dist hw⟩
  · exact ⟨fu, Library.Numerics.Polynomial.nextUp_dist hw⟩

/-- A sum of finite floats at most `2^1024 - 2^972` in magnitude, the largest finite value below
`2^1024 - 2^971`, rounded and moved one step outward, is accepted, finite, and within
`|s| 2^-51 + 2^-1074` of the exact sum `s`. -/
theorem outAdd_close_max (up : Bool) {a b : Float} (fa : Finite a.toBits) (fb : Finite b.toBits)
    (h : |value a.toBits + value b.toBits| ≤ 2 ^ 1024 - 2 ^ 972) :
    (outAdd up a b).status = 0 ∧ Finite (outAdd up a b).value.toBits ∧
      |value (outAdd up a b).value.toBits - (value a.toBits + value b.toBits)| ≤
        |value a.toBits + value b.toBits| / 2 ^ 51 + 1 / 2 ^ 1074 := by
  set s := value a.toBits + value b.toBits
  have hT : |s| < 2 ^ 1024 - 2 ^ 970 := by
    linarith [show (2 : ℝ) ^ 1024 - 2 ^ 972 < 2 ^ 1024 - 2 ^ 970 by norm_num]
  obtain ⟨fm, em⟩ := F64TopPack.add_real_relative_top _ _ fa fb hT
  rw [unitRoundoff_eq] at em
  set q := value (Wasm.IEEE64.add a.toBits b.toBits)
  have hq : |q| ≤ (1 + 1 / 2 ^ 53) * |s| := by
    have := abs_sub_abs_le_abs_sub q s
    linarith
  have hs0 := abs_nonneg s
  have hq' : |q| < 2 ^ 1024 - 2 ^ 971 := by
    have : (1 + 1 / 2 ^ 53 : ℝ) * (2 ^ 1024 - 2 ^ 972) < 2 ^ 1024 - 2 ^ 971 := by norm_num
    nlinarith
  obtain ⟨fn, dn⟩ := neighbor_close_max up fm hq'
  have o := outAdd_outward up a b
  have hs : (outAdd up a b).status = 0 := o.1.mpr ⟨⟨fa, fb⟩, fm, fn⟩
  obtain ⟨ev, -⟩ := o.2 hs
  refine ⟨hs, by rw [ev]; exact fn, ?_⟩
  rw [ev]
  have := abs_sub_le (value (F64Outward.neighbor up (Wasm.IEEE64.add a.toBits b.toBits))) q s
  linarith

/-- A product of finite floats at most `2^1022` in magnitude, rounded and moved one step outward,
is accepted, finite, and within `|p| 2^-51 + 2^-1073` of the exact product `p`. -/
theorem outMul_close_top (up : Bool) {a b : Float} (fa : Finite a.toBits) (fb : Finite b.toBits)
    (h : |value a.toBits * value b.toBits| ≤ 2 ^ 1022) :
    (outMul up a b).status = 0 ∧ Finite (outMul up a b).value.toBits ∧
      |value (outMul up a b).value.toBits - value a.toBits * value b.toBits| ≤
        |value a.toBits * value b.toBits| / 2 ^ 51 + 1 / 2 ^ 1073 := by
  set p := value a.toBits * value b.toBits
  have hT : |p| < 2 ^ 1024 - 2 ^ 970 := by
    linarith [show (2 : ℝ) ^ 1022 < 2 ^ 1024 - 2 ^ 970 by norm_num]
  obtain ⟨fm, em⟩ := F64TopMul.mul_real_top _ _ fa fb hT
  rw [unitRoundoff_eq, underflow_eq] at em
  set q := value (Wasm.IEEE64.mul a.toBits b.toBits)
  have hq : |q| ≤ (1 + 1 / 2 ^ 53) * |p| + 1 / 2 ^ 1075 := by
    have := abs_sub_abs_le_abs_sub q p
    linarith
  have hp0 := abs_nonneg p
  obtain ⟨fn, dn⟩ := neighbor_close_top up fm (by linarith)
  have o := outMul_outward up a b
  have hs : (outMul up a b).status = 0 := o.1.mpr ⟨⟨fa, fb⟩, fm, fn⟩
  obtain ⟨ev, -⟩ := o.2 hs
  refine ⟨hs, by rw [ev]; exact fn, ?_⟩
  rw [ev]
  have := abs_sub_le (value (F64Outward.neighbor up (Wasm.IEEE64.mul a.toBits b.toBits))) q p
  linarith

/-- A sum of finite floats at most `2^1022` in magnitude, rounded and moved one step outward, is
accepted, finite, and within `|s| 2^-51 + 2^-1074` of the exact sum `s`. -/
theorem outAdd_close_top (up : Bool) {a b : Float} (fa : Finite a.toBits) (fb : Finite b.toBits)
    (h : |value a.toBits + value b.toBits| ≤ 2 ^ 1022) :
    (outAdd up a b).status = 0 ∧ Finite (outAdd up a b).value.toBits ∧
      |value (outAdd up a b).value.toBits - (value a.toBits + value b.toBits)| ≤
        |value a.toBits + value b.toBits| / 2 ^ 51 + 1 / 2 ^ 1074 := by
  set s := value a.toBits + value b.toBits
  have hT : |s| < 2 ^ 1024 - 2 ^ 970 := by
    linarith [show (2 : ℝ) ^ 1022 < 2 ^ 1024 - 2 ^ 970 by norm_num]
  obtain ⟨fm, em⟩ := F64TopPack.add_real_relative_top _ _ fa fb hT
  rw [unitRoundoff_eq] at em
  set q := value (Wasm.IEEE64.add a.toBits b.toBits)
  have hq : |q| ≤ (1 + 1 / 2 ^ 53) * |s| := by
    have := abs_sub_abs_le_abs_sub q s
    linarith
  have hs0 := abs_nonneg s
  obtain ⟨fn, dn⟩ := neighbor_close_top up fm (by linarith)
  have o := outAdd_outward up a b
  have hs : (outAdd up a b).status = 0 := o.1.mpr ⟨⟨fa, fb⟩, fm, fn⟩
  obtain ⟨ev, -⟩ := o.2 hs
  refine ⟨hs, by rw [ev]; exact fn, ?_⟩
  rw [ev]
  have := abs_sub_le (value (F64Outward.neighbor up (Wasm.IEEE64.add a.toBits b.toBits))) q s
  linarith

/-- A difference of finite floats at most `2^1022` in magnitude, rounded and moved one step
outward, is accepted, finite, and within `|d| 2^-51 + 2^-1074` of the exact difference `d`. -/
theorem outSub_close_top (up : Bool) {a b : Float} (fa : Finite a.toBits) (fb : Finite b.toBits)
    (h : |value a.toBits - value b.toBits| ≤ 2 ^ 1022) :
    (outSub up a b).status = 0 ∧ Finite (outSub up a b).value.toBits ∧
      |value (outSub up a b).value.toBits - (value a.toBits - value b.toBits)| ≤
        |value a.toBits - value b.toBits| / 2 ^ 51 + 1 / 2 ^ 1074 := by
  set s := value a.toBits - value b.toBits
  have hT : |s| < 2 ^ 1024 - 2 ^ 970 := by
    linarith [show (2 : ℝ) ^ 1022 < 2 ^ 1024 - 2 ^ 970 by norm_num]
  obtain ⟨fm, em⟩ := F64TopPack.sub_real_relative_top _ _ fa fb hT
  rw [unitRoundoff_eq] at em
  set q := value (Wasm.IEEE64.sub a.toBits b.toBits)
  have hq : |q| ≤ (1 + 1 / 2 ^ 53) * |s| := by
    have := abs_sub_abs_le_abs_sub q s
    linarith
  have hs0 := abs_nonneg s
  obtain ⟨fn, dn⟩ := neighbor_close_top up fm (by linarith)
  have o := outSub_outward up a b
  have hs : (outSub up a b).status = 0 := o.1.mpr ⟨⟨fa, fb⟩, fm, fn⟩
  obtain ⟨ev, -⟩ := o.2 hs
  refine ⟨hs, by rw [ev]; exact fn, ?_⟩
  rw [ev]
  have := abs_sub_le (value (F64Outward.neighbor up (Wasm.IEEE64.sub a.toBits b.toBits))) q s
  linarith

theorem scaledMagnitude_ne {b : UInt64} (h : value b ≠ 0) : Wasm.IEEE64.scaledMagnitude b ≠ 0 :=
  fun hm => h (by simp [value, Wasm.IEEE64.scaledValue, hm])

/-- A quotient of finite floats at most `2^899` in magnitude, by a divisor of nonzero value,
rounded and moved one step outward, is accepted, finite, and within `|x| 2^-51 + 2^-1073` of the
exact quotient `x`. -/
theorem outDiv_close (up : Bool) {a b : Float} (fa : Finite a.toBits) (fb : Finite b.toBits)
    (hb : value b.toBits ≠ 0) (h : |value a.toBits / value b.toBits| ≤ 2 ^ 899) :
    (outDiv up a b).status = 0 ∧ Finite (outDiv up a b).value.toBits ∧
      |value (outDiv up a b).value.toBits - value a.toBits / value b.toBits| ≤
        |value a.toBits / value b.toBits| / 2 ^ 51 + 1 / 2 ^ 1073 := by
  set p := value a.toBits / value b.toBits
  obtain ⟨fm, em⟩ := F64DivBounds.div_real_mixed _ _ fa fb (scaledMagnitude_ne hb)
    (by linarith [show (2 : ℝ) ^ 899 < 2 ^ 1022 by norm_num])
  rw [unitRoundoff_eq, underflow_eq] at em
  set q := value (Wasm.IEEE64.div a.toBits b.toBits)
  have hq : |q| ≤ (1 + 1 / 2 ^ 53) * |p| + 1 / 2 ^ 1075 := by
    have := abs_sub_abs_le_abs_sub q p
    linarith
  have hp0 := abs_nonneg p
  obtain ⟨fn, dn⟩ := neighbor_close_top up fm (by linarith)
  have o := outDiv_outward up a b
  have hs : (outDiv up a b).status = 0 := o.1.mpr ⟨⟨fa, fb, hb⟩, fm, fn⟩
  obtain ⟨ev, -⟩ := o.2 hs
  refine ⟨hs, by rw [ev]; exact fn, ?_⟩
  rw [ev]
  have := abs_sub_le (value (F64Outward.neighbor up (Wasm.IEEE64.div a.toBits b.toBits))) q p
  linarith

/-! ### The magnitude bound -/

theorem magTerm_close {w l u : Float} (fw : Finite w.toBits) (fl : Finite l.toBits)
    (fu : Finite u.toBits)
    (hm : |value w.toBits| * max |value l.toBits| |value u.toBits| ≤ 2 ^ 1022) :
    (magTerm w l u).status = 0 ∧ Finite (magTerm w l u).value.toBits ∧
      |value (magTerm w l u).value.toBits -
          (|value w.toBits| * max |value l.toBits| |value u.toBits|)| ≤
        |value w.toBits| * max |value l.toBits| |value u.toBits| / 2 ^ 51 + 1 / 2 ^ 1073 := by
  obtain ⟨-, em⟩ := fmax_value (abs_finite fl) (abs_finite fu)
  have hp : value w.abs.toBits * value (fmax l.abs u.abs).toBits =
      |value w.toBits| * max |value l.toBits| |value u.toBits| := by
    rw [em, abs_value, abs_value, abs_value]
  have h0 : 0 ≤ |value w.toBits| * max |value l.toBits| |value u.toBits| :=
    mul_nonneg (abs_nonneg _) ((abs_nonneg _).trans (le_max_left _ _))
  unfold magTerm
  have := outMul_close_top true (abs_finite fw)
    (fmax_value (abs_finite fl) (abs_finite fu)).1 (by rw [hp, abs_of_nonneg h0]; exact hm)
  rwa [hp, abs_of_nonneg h0] at this

/-- The state of `magBound` after `k` terms is accepted, finite, and within
`k (S_k 2^-49 + 2^-1071)` of `S_k`. -/
def MagClose (w lo hi : Array Float) (k : ℕ) (s : Checked) : Prop :=
  s.status = 0 ∧ Finite s.value.toBits ∧
    |value s.value.toBits - magSum w lo hi k| ≤ k * (magSum w lo hi k / 2 ^ 49 + 1 / 2 ^ 1071)

/-- **Acceptance and distance of the magnitude bound.**  For finite elements, at most `2^29`
terms, and `S ≤ 2^1021`, `magBound` is accepted, finite, and within `n (S 2^-49 + 2^-1071)` of
`S = Σᵢ |wᵢ| max(|lᵢ|, |uᵢ|)`. -/
theorem magBound_close {w lo hi : Array Float} (hn : w.size ≤ 2 ^ 29)
    (hf : ∀ i < w.size, Finite w[i]!.toBits ∧ Finite lo[i]!.toBits ∧ Finite hi[i]!.toBits)
    (hm : magSum w lo hi w.size ≤ 2 ^ 1021) : MagClose w lo hi w.size (magBound w lo hi) := by
  have hw64 : w.size < 2 ^ 64 := lt_of_le_of_lt hn (by norm_num)
  unfold magBound
  have := LeanExe.Dialect.loop_induction (n := w.size.toUInt64) (init := (⟨0, 0.0⟩ : Checked))
    (f := fun i s =>
      let t := magTerm w[i.toNat]! lo[i.toNat]! hi[i.toNat]!
      if s.status == 0 && t.status == 0 then outAdd true s.value t.value else rejectedChecked)
    (MagClose w lo hi) ⟨rfl, zero_lit_value.1, by simp [magSum, zero_lit_value.2]⟩
    (fun k s hk h => by
      rw [toNat_toUInt64 hw64] at hk
      simp only [ofNat_toNat (hk.trans hw64)]
      obtain ⟨ss, fs, ds⟩ := h
      obtain ⟨fw, fl, fu⟩ := hf k hk
      have hS0 := magSum_nonneg w lo hi k
      have hSn : magSum w lo hi (k + 1) ≤ 2 ^ 1021 := (magSum_mono w lo hi hk).trans hm
      have hm0 : 0 ≤ |val w k| * max |val lo k| |val hi k| :=
        mul_nonneg (abs_nonneg _) ((abs_nonneg _).trans (le_max_left _ _))
      rw [magSum_succ] at hSn
      obtain ⟨ts, ft, dt⟩ := magTerm_close fw fl fu (by linarith)
      have hk29 : k < 2 ^ 29 := lt_of_lt_of_le hk hn
      have hxy := step_sum_bound hk29 hS0 (by rw [abs_of_nonneg hS0]) (by rw [abs_of_nonneg hm0])
        ds dt
      obtain ⟨s1, f1, d1⟩ := outAdd_close_top true fs ft (by nlinarith)
      have hc : (s.status == 0 && (magTerm w[k]! lo[k]! hi[k]!).status == 0) = true := by
        simp [ss, ts]
      simp only [hc, ite_true]
      refine ⟨s1, f1, ?_⟩
      rw [magSum_succ, Nat.cast_succ]
      exact step_dist hk29 hS0 (by rw [abs_of_nonneg hS0]) (by rw [abs_of_nonneg hm0]) ds dt d1)
  rw [toNat_toUInt64 hw64] at this
  exact this

/-! ### The error budget -/

theorem gamma_nonneg {n : ℝ} (h : n ≤ 2 ^ 29) (h0 : 0 ≤ n) : 0 ≤ n / (2 ^ 53 - n) :=
  div_nonneg h0 (by linarith)

theorem gamma_le {n : ℝ} (h : n ≤ 2 ^ 29) : n / (2 ^ 53 - n) ≤ 1 / 2 ^ 23 := by
  rw [div_le_div_iff₀ (by linarith) (by positivity)]
  linarith

/-- The upper bound of the error budget, over plain reals. -/
theorem budget_arith {γ g Mb s t E nn : ℝ} (hγ0 : 0 ≤ γ) (hMb : 0 ≤ Mb) (hn0 : 0 ≤ nn)
    (hg0 : 0 ≤ g) (hg : |g - γ| ≤ |γ| / 2 ^ 51 + 1 / 2 ^ 1073)
    (hs : |s - g * Mb| ≤ |g * Mb| / 2 ^ 51 + 1 / 2 ^ 1073)
    (ht : |t - nn * (1 / 2 ^ 1074)| ≤ |nn * (1 / 2 ^ 1074)| / 2 ^ 51 + 1 / 2 ^ 1073)
    (hE : |E - (s + t)| ≤ |s + t| / 2 ^ 51 + 1 / 2 ^ 1074) (hs0 : 0 ≤ s) (ht0 : 0 ≤ t) :
    E ≤ (γ * Mb + nn / 2 ^ 1074) * (1 + 1 / 2 ^ 49) + Mb / 2 ^ 1072 + 1 / 2 ^ 1071 := by
  rw [abs_of_nonneg hγ0] at hg
  rw [abs_of_nonneg (mul_nonneg hg0 hMb)] at hs
  rw [abs_of_nonneg (by positivity : (0 : ℝ) ≤ nn * (1 / 2 ^ 1074))] at ht
  rw [abs_of_nonneg (add_nonneg hs0 ht0)] at hE
  have hg' := (abs_sub_le_iff.mp hg).1
  have hs' := (abs_sub_le_iff.mp hs).1
  have ht' := (abs_sub_le_iff.mp ht).1
  have hE' := (abs_sub_le_iff.mp hE).1
  have hgm : g * Mb ≤ (γ + γ / 2 ^ 51 + 1 / 2 ^ 1073) * Mb :=
    mul_le_mul_of_nonneg_right (by linarith) hMb
  have hγMb : 0 ≤ γ * Mb := mul_nonneg hγ0 hMb
  linarith

/-- **Acceptance and size of the error budget.**  For `1 ≤ n ≤ 2^29` and a finite `m` with
`0 ≤ m ≤ 2^1021`, `budget n m` is accepted, finite, and at most
`(γ_n m + n 2^-1074)(1 + 2^-49) + m 2^-1072 + 2^-1071`. -/
theorem budget_close {n : UInt64} {m : Float} (hn1 : 1 ≤ n.toNat) (hn : n.toNat ≤ 2 ^ 29)
    (fm : Finite m.toBits) (hm0 : 0 ≤ value m.toBits) (hm : value m.toBits ≤ 2 ^ 1021) :
    (budget n m).status = 0 ∧ Finite (budget n m).value.toBits ∧
      value (budget n m).value.toBits ≤
        ((n.toNat : ℝ) / (2 ^ 53 - n.toNat) * value m.toBits + n.toNat / 2 ^ 1074) *
          (1 + 1 / 2 ^ 49) + value m.toBits / 2 ^ 1072 + 1 / 2 ^ 1071 := by
  have hn52 : n.toNat < 2 ^ 52 := by omega
  obtain ⟨fn, vn⟩ := toFloat_value (n := n) (by omega)
  obtain ⟨fd, vd⟩ := two53_sub_value hn52
  have hnr : (n.toNat : ℝ) ≤ 2 ^ 29 := by exact_mod_cast hn
  have hn0 : (0 : ℝ) ≤ n.toNat := Nat.cast_nonneg _
  have hγ0 := gamma_nonneg hnr hn0
  have hγ1 := gamma_le hnr
  set γ := (n.toNat : ℝ) / (2 ^ 53 - n.toNat) with hγ
  have hd0 : value (9007199254740992 - n).toFloat.toBits ≠ 0 := by rw [vd]; linarith
  have hq : value n.toFloat.toBits / value (9007199254740992 - n).toFloat.toBits = γ := by
    rw [vn, vd]
  obtain ⟨gs, fg, dg⟩ := outDiv_close true fn fd hd0 (by
    rw [hq, abs_of_nonneg hγ0]; linarith [show (1 : ℝ) / 2 ^ 23 ≤ 2 ^ 899 by norm_num])
  rw [hq] at dg
  set g := outDiv true n.toFloat (9007199254740992 - n).toFloat
  obtain ⟨-, -, -, sg⟩ := outDiv_accepted gs
  obtain ⟨-, bg⟩ := upper sg
  rw [vn, vd] at bg
  have hg0 : 0 ≤ value g.value.toBits := hγ0.trans bg
  have hg1 : value g.value.toBits ≤ 1 := by
    have := (abs_sub_le_iff.mp dg).1
    rw [abs_of_nonneg hγ0] at this
    linarith [show (1 : ℝ) / 2 ^ 23 + 1 / 2 ^ 23 / 2 ^ 51 + 1 / 2 ^ 1073 ≤ 1 by norm_num]
  have hnt : value n.toFloat.toBits * value minSub.toBits = n.toNat * (1 / 2 ^ 1074) := by
    rw [vn, minSub_value.2]
  obtain ⟨ts, ft, dt⟩ := outMul_close_top true fn minSub_value.1 (by
    rw [hnt, abs_of_nonneg (by positivity)]
    linarith [show (2 : ℝ) ^ 29 * (1 / 2 ^ 1074) ≤ 2 ^ 1022 by norm_num,
      mul_le_mul_of_nonneg_right hnr (by positivity : (0 : ℝ) ≤ 1 / 2 ^ 1074)])
  rw [hnt] at dt
  set t := outMul true n.toFloat minSub
  have hgm : value g.value.toBits * value m.toBits ≤ 2 ^ 1021 := by
    calc value g.value.toBits * value m.toBits ≤ 1 * 2 ^ 1021 :=
          mul_le_mul hg1 hm hm0 (by norm_num)
      _ = 2 ^ 1021 := one_mul _
  have hgm0 : 0 ≤ value g.value.toBits * value m.toBits := mul_nonneg hg0 hm0
  obtain ⟨ss, fs, ds⟩ := outMul_close_top true fg fm (by
    rw [abs_of_nonneg hgm0]; linarith [show (2 : ℝ) ^ 1021 ≤ 2 ^ 1022 by norm_num])
  set s := outMul true g.value m
  obtain ⟨-, -, so⟩ := outMul_accepted ss
  obtain ⟨-, bs⟩ := upper so
  obtain ⟨-, -, sto⟩ := outMul_accepted ts
  obtain ⟨-, bt⟩ := upper sto
  rw [hnt] at bt
  have hs0 : 0 ≤ value s.value.toBits := hgm0.trans bs
  have ht0 : 0 ≤ value t.value.toBits := (by positivity : (0 : ℝ) ≤ n.toNat * (1 / 2 ^ 1074)).trans bt
  have hst : |value s.value.toBits + value t.value.toBits| ≤ 2 ^ 1022 := by
    rw [abs_of_nonneg (add_nonneg hs0 ht0)]
    have := (abs_sub_le_iff.mp ds).1
    have := (abs_sub_le_iff.mp dt).1
    rw [abs_of_nonneg hgm0] at *
    rw [abs_of_nonneg (by positivity : (0 : ℝ) ≤ n.toNat * (1 / 2 ^ 1074))] at *
    nlinarith
  obtain ⟨es, fe, de⟩ := outAdd_close_top true fs ft hst
  have hb : budget n m = outAdd true s.value t.value := by
    have c1 : ((outDiv true n.toFloat (9007199254740992 - n).toFloat).status == 0 &&
        (outMul true n.toFloat minSub).status == 0) = true := by
      simp only [Bool.and_eq_true, beq_iff_eq]
      exact ⟨gs, ts⟩
    have c2 : ((outMul true (outDiv true n.toFloat (9007199254740992 - n).toFloat).value
        m).status == 0) = true := by
      simp only [beq_iff_eq]
      exact ss
    unfold budget
    simp only []
    rw [ite_eq_left c1, ite_eq_left c2]
  rw [hb]
  refine ⟨es, fe, ?_⟩
  exact budget_arith hγ0 hm0 hn0 hg0 dg ds dt de hs0 ht0

/-! ### The ends -/

/-- **The arithmetic of an end**, over plain reals.  A sum `x` within `γ M + n 2^-1074` of the
exact end `L`, widened by a bound `e` between `γ Mb + n 2^-1074` and the bound of `budget_close`,
for a magnitude bound `Mb ≥ M` within `n (M 2^-49 + 2^-1071)` of `M ≥ |L|`, is at most `2^1022`
from 0, and its rounding `v` lies within `2 γ M (1 + 2^-18) + M 2^-50 + (n + 1) 2^-1071` of `L`,
for `1 ≤ n ≤ 2^29`, `0 ≤ γ ≤ 2^-23`, and `M ≤ 2^1021`. -/
theorem end_arith {nn γ M Mb L x e : ℝ} (hn1 : 1 ≤ nn) (hn29 : nn ≤ 2 ^ 29) (hγ0 : 0 ≤ γ)
    (hγ1 : γ ≤ 1 / 2 ^ 23) (hM0 : 0 ≤ M) (hM : M ≤ 2 ^ 1021)
    (hMbM : M ≤ Mb) (hMb : |Mb - M| ≤ nn * (M / 2 ^ 49 + 1 / 2 ^ 1071)) (hL : |L| ≤ M)
    (hx : |x - L| ≤ γ * M + nn / 2 ^ 1074) (he1 : γ * Mb + nn / 2 ^ 1074 ≤ e)
    (he2 : e ≤ (γ * Mb + nn / 2 ^ 1074) * (1 + 1 / 2 ^ 49) + Mb / 2 ^ 1072 + 1 / 2 ^ 1071) :
    |x - e| ≤ 2 ^ 1022 ∧ ∀ v : ℝ, |v - (x - e)| ≤ |x - e| / 2 ^ 51 + 1 / 2 ^ 1074 →
      |v - L| ≤ 2 * γ * M * (1 + 1 / 2 ^ 18) + M / 2 ^ 50 + (nn + 1) / 2 ^ 1071 := by
  have hnM : nn * M ≤ 2 ^ 29 * M := mul_le_mul_of_nonneg_right hn29 hM0
  have hMb' := abs_sub_le_iff.mp hMb
  have hMb3 : Mb ≤ M * (1 + 1 / 2 ^ 20) + nn / 2 ^ 1071 := by nlinarith
  have hMb0 : 0 ≤ Mb := hM0.trans hMbM
  have hγMb : γ * Mb ≤ γ * (M * (1 + 1 / 2 ^ 20) + nn / 2 ^ 1071) :=
    mul_le_mul_of_nonneg_left hMb3 hγ0
  have hγMb0 : 0 ≤ γ * Mb := mul_nonneg hγ0 hMb0
  have hγM : γ * M ≤ 1 / 2 ^ 23 * M := mul_le_mul_of_nonneg_right hγ1 hM0
  have hγM0 : 0 ≤ γ * M := mul_nonneg hγ0 hM0
  have hγn : γ * nn ≤ 1 / 2 ^ 23 * nn := mul_le_mul_of_nonneg_right hγ1 (by linarith)
  have hx' := abs_sub_le_iff.mp hx
  have hL' := abs_le.mp hL
  have he0 : 0 ≤ e := by
    have : (0 : ℝ) ≤ nn / 2 ^ 1074 := by positivity
    linarith
  have hxe : |x - e| ≤ M + γ * M + nn / 2 ^ 1074 + e := by
    rw [abs_le]
    constructor <;> linarith
  have hxe' : |x - e| ≤ 2 ^ 1022 := by
    refine hxe.trans ?_
    nlinarith
  refine ⟨hxe', fun v hv => ?_⟩
  have t1 : |v - L| ≤ |v - (x - e)| + |x - L| + e := by
    have h1 := abs_sub_le v (x - e) L
    have h2 : |x - e - L| ≤ |x - L| + e := by
      rw [show x - e - L = (x - L) + (-e) by ring]
      exact (abs_add_le _ _).trans (by rw [abs_neg, abs_of_nonneg he0])
    linarith
  have hv' : |v - (x - e)| ≤ (M + γ * M + nn / 2 ^ 1074 + e) / 2 ^ 51 + 1 / 2 ^ 1074 := by
    have : |x - e| / 2 ^ 51 ≤ (M + γ * M + nn / 2 ^ 1074 + e) / 2 ^ 51 :=
      div_le_div_of_nonneg_right hxe (by positivity)
    linarith
  nlinarith

/-- **Acceptance and distance of the ends.**  For valid input of `1 ≤ n ≤ 2^29` terms and an
accepted magnitude bound at most `2^1021`, the error bound and both ends are accepted, and each
end lies within `2 γ_n S (1 + 2^-18) + S 2^-50 + (n + 1) 2^-1071` of the exact end. -/
theorem ends_close {w lo hi : Array Float} (hv : Valid w lo hi) (hn1 : 0 < w.size)
    (hn : w.size ≤ 2 ^ 29) (hms : (magBound w lo hi).status = 0)
    (hm : value (magBound w lo hi).value.toBits ≤ 2 ^ 1021) :
    (errBound w lo hi).status = 0 ∧ (lowEnd w lo hi).status = 0 ∧
      (highEnd w lo hi).status = 0 ∧
      |value (lowEnd w lo hi).value.toBits - lowSum w lo hi w.size| ≤
        2 * (w.size / (2 ^ 53 - w.size)) * magSum w lo hi w.size * (1 + 1 / 2 ^ 18) +
          magSum w lo hi w.size / 2 ^ 50 + (w.size + 1) / 2 ^ 1071 ∧
      |value (highEnd w lo hi).value.toBits - highSum w lo hi w.size| ≤
        2 * (w.size / (2 ^ 53 - w.size)) * magSum w lo hi w.size * (1 + 1 / 2 ^ 18) +
          magSum w lo hi w.size / 2 ^ 50 + (w.size + 1) / 2 ^ 1071 := by
  have hw64 : w.size < 2 ^ 64 := lt_of_le_of_lt hn (by norm_num)
  have hn52 : w.size < 2 ^ 52 := lt_of_le_of_lt hn (by norm_num)
  have hf : ∀ i < w.size, Finite w[i]!.toBits ∧ Finite lo[i]!.toBits ∧ Finite hi[i]!.toBits :=
    fun i hk => ⟨(hv.2.2 i hk).1, (hv.2.2 i hk).2.1, (hv.2.2 i hk).2.2.1⟩
  obtain ⟨fm, hSm⟩ := magBound_ge hw64 (fun i hk => ⟨(hf i hk).2.1, (hf i hk).2.2⟩) hms
  have hS0 := magSum_nonneg w lo hi w.size
  have hM21 := hSm.trans hm
  obtain ⟨-, -, dm⟩ := magBound_close hn hf hM21
  have hnt : (w.size.toUInt64).toNat = w.size := toNat_toUInt64 hw64
  obtain ⟨es, fe, de⟩ := budget_close (n := w.size.toUInt64) (m := (magBound w lo hi).value)
    (by rw [hnt]; omega) (by rw [hnt]; exact hn) fm (hS0.trans hSm) hm
  obtain ⟨-, be⟩ := budget_ge (by rw [hnt]; exact hn52) (hS0.trans hSm) es
  rw [hnt] at de be
  obtain ⟨fsl, el⟩ := selDot_err false hv hn52 hM21
  obtain ⟨fsh, eh⟩ := selDot_err true hv hn52 hM21
  rw [selSum_false] at el
  rw [selSum_true] at eh
  have hnr : (w.size : ℝ) ≤ 2 ^ 29 := by exact_mod_cast hn
  have hn1r : (1 : ℝ) ≤ w.size := by exact_mod_cast hn1
  have hγ0 := gamma_nonneg hnr (Nat.cast_nonneg _)
  have hγ1 := gamma_le hnr
  set e := (budget w.size.toUInt64 (magBound w lo hi).value).value
  obtain ⟨b1, d1⟩ := end_arith hn1r hnr hγ0 hγ1 hS0 hM21 hSm dm (abs_lowSum_le w lo hi _) el be de
  have el2 : |-value (selDot true w lo hi).toBits - -highSum w lo hi w.size| ≤
      w.size / (2 ^ 53 - w.size) * magSum w lo hi w.size + w.size / 2 ^ 1074 := by
    rw [show -value (selDot true w lo hi).toBits - -highSum w lo hi w.size =
      -(value (selDot true w lo hi).toBits - highSum w lo hi w.size) by ring, abs_neg]
    exact eh
  obtain ⟨b2, d2⟩ := end_arith hn1r hnr hγ0 hγ1 hS0 hM21 hSm dm
    (by rw [abs_neg]; exact abs_highSum_le w lo hi _) el2 be de
  have b2' : |value (selDot true w lo hi).toBits + value e.toBits| ≤ 2 ^ 1022 := by
    rw [show value (selDot true w lo hi).toBits + value e.toBits =
      -(-value (selDot true w lo hi).toBits - value e.toBits) by ring, abs_neg]
    exact b2
  obtain ⟨ls, -, dl⟩ := outSub_close_top false fsl fe b1
  obtain ⟨hs, -, dh⟩ := outAdd_close_top true fsh fe b2'
  refine ⟨es, ls, hs, d1 _ dl, ?_⟩
  have := d2 (-value (outAdd true (selDot true w lo hi) e).value.toBits) (by
    rw [show -value (outAdd true (selDot true w lo hi) e).value.toBits -
        (-value (selDot true w lo hi).toBits - value e.toBits) =
      -(value (outAdd true (selDot true w lo hi) e).value.toBits -
        (value (selDot true w lo hi).toBits + value e.toBits)) by ring, abs_neg,
      show -value (selDot true w lo hi).toBits - value e.toBits =
        -(value (selDot true w lo hi).toBits + value e.toBits) by ring, abs_neg]
    exact dh)
  rw [show -value (outAdd true (selDot true w lo hi) e).value.toBits - -highSum w lo hi w.size =
    -(value (outAdd true (selDot true w lo hi) e).value.toBits - highSum w lo hi w.size) by ring,
    abs_neg] at this
  exact this

/-! ### The result -/

/-- **Acceptance after the input check.**  Valid input of at most `2^29` terms with
`S ≤ 2^1021 (1 - 2^-20)` is accepted. -/
theorem dotCore_accepts {w lo hi : Array Float} (hn : w.size ≤ 2 ^ 29) (hv : Valid w lo hi)
    (hm : magSum w lo hi w.size ≤ 2 ^ 1021 * (1 - 1 / 2 ^ 20)) : (dotCore w lo hi).status = 0 := by
  have hw64 : w.size < 2 ^ 64 := lt_of_le_of_lt hn (by norm_num)
  have hf : ∀ i < w.size, Finite w[i]!.toBits ∧ Finite lo[i]!.toBits ∧ Finite hi[i]!.toBits :=
    fun i hk => ⟨(hv.2.2 i hk).1, (hv.2.2 i hk).2.1, (hv.2.2 i hk).2.2.1⟩
  unfold dotCore
  simp only []
  by_cases h0 : (w.size.toUInt64 == 0) = true
  · rw [ite_eq_left h0]
  rw [ite_eq_right h0]
  have hpos : 0 < w.size := Nat.pos_of_ne_zero fun he => h0 (by rw [he]; rfl)
  have h1 : w.size.toUInt64 < 4503599627370496 := by
    rw [UInt64.lt_iff_toNat_lt, toNat_toUInt64 hw64]
    exact lt_of_le_of_lt hn (by decide)
  rw [ite_eq_left h1]
  have hS0 := magSum_nonneg w lo hi w.size
  have hm21 : magSum w lo hi w.size ≤ 2 ^ 1021 := by
    linarith [show (2 : ℝ) ^ 1021 * (1 - 1 / 2 ^ 20) ≤ 2 ^ 1021 by norm_num]
  obtain ⟨ms, fm, dm⟩ := magBound_close hn hf hm21
  have hnr : (w.size : ℝ) ≤ 2 ^ 29 := by exact_mod_cast hn
  have hnM := mul_le_mul_of_nonneg_right hnr
    (by positivity : (0 : ℝ) ≤ magSum w lo hi w.size / 2 ^ 49 + 1 / 2 ^ 1071)
  have hmv : value (magBound w lo hi).value.toBits ≤ 2 ^ 1021 := by
    have := (abs_sub_le_iff.mp dm).1
    linarith
  have h2 : ((magBound w lo hi).status == 0 && (magBound w lo hi).value ≤ magLimit) = true := by
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]
    exact ⟨ms, (le_iff_value fm magLimit_value.1).mpr (by rw [magLimit_value.2]; exact hmv)⟩
  rw [ite_eq_left h2]
  obtain ⟨es, ls, hs, -, -⟩ := ends_close hv hpos hn ms hmv
  have h3 : ((budget w.size.toUInt64 (magBound w lo hi).value).status == 0) = true := by
    simp only [beq_iff_eq]
    exact es
  rw [ite_eq_left h3]
  change (join true (lowEnd w lo hi) (highEnd w lo hi)).status = 0
  simp [join, ls, hs]

/-- **Distance after the input check.**  For valid input of at most `2^29` terms, each end of an
accepted result lies within `2 γ_n S (1 + 2^-18) + S 2^-50 + (n + 1) 2^-1071` of the exact end. -/
theorem dotCore_near {w lo hi : Array Float} (hn : w.size ≤ 2 ^ 29) (hv : Valid w lo hi)
    (h : (dotCore w lo hi).status = 0) :
    |value (dotCore w lo hi).lo.toBits - lowSum w lo hi w.size| ≤
        2 * (w.size / (2 ^ 53 - w.size)) * magSum w lo hi w.size * (1 + 1 / 2 ^ 18) +
          magSum w lo hi w.size / 2 ^ 50 + (w.size + 1) / 2 ^ 1071 ∧
      |value (dotCore w lo hi).hi.toBits - highSum w lo hi w.size| ≤
        2 * (w.size / (2 ^ 53 - w.size)) * magSum w lo hi w.size * (1 + 1 / 2 ^ 18) +
          magSum w lo hi w.size / 2 ^ 50 + (w.size + 1) / 2 ^ 1071 := by
  have hw64 : w.size < 2 ^ 64 := lt_of_le_of_lt hn (by norm_num)
  rcases dotCore_cases hw64 h with ⟨h0, he⟩ | ⟨hpos, -, hms, hml, -, -, -, he⟩
  · rw [he, h0]
    simp [lowSum, highSum, magSum, zero_lit_value.2]
  · obtain ⟨fm, -⟩ := magBound_ge hw64
      (fun i hk => ⟨(hv.2.2 i hk).2.1, (hv.2.2 i hk).2.2.1⟩) hms
    obtain ⟨-, -, -, d1, d2⟩ := ends_close hv hpos hn hms (hml fm)
    rw [he]
    exact ⟨d1, d2⟩

/-- An accepted result after the input check has `S ≤ 2^1021`. -/
theorem dotCore_mag {w lo hi : Array Float} (hw : w.size < 2 ^ 64) (hv : Valid w lo hi)
    (h : (dotCore w lo hi).status = 0) : magSum w lo hi w.size ≤ 2 ^ 1021 := by
  rcases dotCore_cases hw h with ⟨h0, -⟩ | ⟨-, -, hms, hml, -, -, -, -⟩
  · rw [h0]
    simp [magSum]
  · obtain ⟨fm, hSm⟩ := magBound_ge hw
      (fun i hk => ⟨(hv.2.2 i hk).2.1, (hv.2.2 i hk).2.2.1⟩) hms
    exact hSm.trans (hml fm)

theorem validDot_of_valid {w lo hi : Array Float} (hw : w.size < 2 ^ 64) (hv : Valid w lo hi) :
    validDot w lo hi = true :=
  (validDot_iff hw (by rw [hv.1]; exact hw) (by rw [hv.2.1]; exact hw)).mpr hv

/-- **Acceptance.**  Valid input of at most `2^29` terms with
`S = Σᵢ |wᵢ| max(|lᵢ|, |uᵢ|) ≤ 2^1021 (1 - 2^-20)` is accepted. -/
theorem dotEnclosure_accepts {w lo hi : Array Float} (hn : w.size ≤ 2 ^ 29) (hv : Valid w lo hi)
    (hm : magnitude (vec w.size w) (vec w.size lo) (vec w.size hi) ≤ 2 ^ 1021 * (1 - 1 / 2 ^ 20)) :
    (dotEnclosure w lo hi).status = 0 := by
  have hw64 : w.size < 2 ^ 64 := lt_of_le_of_lt hn (by norm_num)
  rw [dotEnclosure_eq, ite_eq_left (validDot_of_valid hw64 hv)]
  rw [magnitude_eq] at hm
  exact dotCore_accepts hn hv hm

/-- **Rejection above the premise of `dot_bound`.**  Valid input of at most `2^29` terms with
`S > 2^1021` has status 1. -/
theorem dotEnclosure_rejects {w lo hi : Array Float} (hn : w.size ≤ 2 ^ 29) (hv : Valid w lo hi)
    (hm : 2 ^ 1021 < magnitude (vec w.size w) (vec w.size lo) (vec w.size hi)) :
    (dotEnclosure w lo hi).status = 1 := by
  have hw64 : w.size < 2 ^ 64 := lt_of_le_of_lt hn (by norm_num)
  have hvd := validDot_of_valid hw64 hv
  rw [magnitude_eq] at hm
  rw [dotEnclosure_eq, ite_eq_left hvd]
  rcases dotCore_status w lo hi with h | h
  · exact absurd (dotCore_mag hw64 hv h) (not_le.mpr hm)
  · exact h

/-- **Accuracy of every accepted result.**  For at most `2^29` terms, each end of an accepted
result lies within `2 γ_n S (1 + 2^-18) + S 2^-50 + (n + 1) 2^-1071` of the corresponding end of
the exact range, with `γ_n = n / (2^53 - n)` and `S = Σᵢ |wᵢ| max(|lᵢ|, |uᵢ|)`. -/
theorem dotEnclosure_near {w lo hi : Array Float} (hn : w.size ≤ 2 ^ 29) (hl : lo.size < 2 ^ 64)
    (hh : hi.size < 2 ^ 64) (h : (dotEnclosure w lo hi).status = 0) :
    |value (dotEnclosure w lo hi).lo.toBits -
        lowerEnd (vec w.size w) (vec w.size lo) (vec w.size hi)| ≤
      2 * (w.size / (2 ^ 53 - w.size)) * magnitude (vec w.size w) (vec w.size lo) (vec w.size hi) *
          (1 + 1 / 2 ^ 18) +
        magnitude (vec w.size w) (vec w.size lo) (vec w.size hi) / 2 ^ 50 +
        (w.size + 1) / 2 ^ 1071 ∧
    |value (dotEnclosure w lo hi).hi.toBits -
        upperEnd (vec w.size w) (vec w.size lo) (vec w.size hi)| ≤
      2 * (w.size / (2 ^ 53 - w.size)) * magnitude (vec w.size w) (vec w.size lo) (vec w.size hi) *
          (1 + 1 / 2 ^ 18) +
        magnitude (vec w.size w) (vec w.size lo) (vec w.size hi) / 2 ^ 50 +
        (w.size + 1) / 2 ^ 1071 := by
  have hw64 : w.size < 2 ^ 64 := lt_of_le_of_lt hn (by norm_num)
  rw [lowerEnd_eq, upperEnd_eq, magnitude_eq]
  rw [dotEnclosure_eq] at h ⊢
  by_cases hvd : validDot w lo hi = true
  · rw [ite_eq_left hvd] at h ⊢
    exact dotCore_near hn ((validDot_iff hw64 hl hh).mp hvd) h
  · rw [ite_eq_right hvd] at h
    exact absurd h (by decide)

end Library.Numerics.LinearAlgebra.Inflated
