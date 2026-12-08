module

public import Library.Numerics.Interval.Elementary.HyperbolicProof
public import Library.Numerics.Polynomial.IntervalAccept

@[expose] public section

/-!
Distances of the ends of `outward4` and `tanhI` from the function's values.  A word within three
steps of the nearest-even reference of `y` lies at most three positions from it, so the lower end
of `outward4`, four steps down, lies at most seven positions below the reference, and eight steps
up from the end pass it.  For `|y| ≤ 1` the end and the eight steps stay within magnitude 4, where
a step is at most `2^-49` (`Polynomial.nextUp_dist`), so the end lies within `2^-46` below `y`
(`outward4_lower_close`), and the upper end mirrors it (`outward4_upper_close`).  The values of
`tanh` lie in `[-1, 1]`, and the library's `tanh` is within three steps, which gives
`tanhI_lower_close` and `tanhI_upper_close`.
-/

namespace Library.Numerics.Interval

open Library.Numerics.Float64 LeanExe.ProofKit
open LeanExe.ProofKit.F64SignedRounding (position WithinSteps roundNearestEven)
open LeanExe.ProofKit.F64Adjacent (nextUp nextDown)
open CodeLib.IEEE64 (value Finite)

set_option exponentiation.threshold 4096

/-- `k` steps up from a finite word, while the magnitudes stay at most 4: the position rises by
`k` and the value by at most `k / 2^49`. -/
theorem nextUp_walk : ∀ (k : ℕ) {w : UInt64}, Finite w → |value w| + k / 2 ^ 49 ≤ 4 →
    Finite (nextUp^[k] w) ∧ position (nextUp^[k] w) = position w + k ∧
      value (nextUp^[k] w) ≤ value w + k / 2 ^ 49
  | 0, w, hw, _ => by simp [hw]
  | k + 1, w, hw, hb => by
    push_cast at hb
    have hk : (0 : ℝ) ≤ k / 2 ^ 49 := by positivity
    have h4 : |value w| ≤ 4 := by linarith [show (0 : ℝ) ≤ 1 / 2 ^ 49 by positivity]
    obtain ⟨fu, -⟩ := Library.Numerics.Polynomial.neighbors_finite hw
      (h4.trans_lt (by norm_num))
    have hstep : |value (nextUp w) - value w| ≤ 1 / 2 ^ 49 :=
      calc _ ≤ |value w| / 2 ^ 52 + 1 / 2 ^ 1074 := Library.Numerics.Polynomial.nextUp_dist hw
        _ ≤ 4 / 2 ^ 52 + 1 / 2 ^ 1074 := by gcongr
        _ ≤ 1 / 2 ^ 49 := by norm_num
    have hm : |value (nextUp w)| + k / 2 ^ 49 ≤ 4 := by
      have := abs_sub_abs_le_abs_sub (value (nextUp w)) (value w)
      linarith
    obtain ⟨f, p, v⟩ := nextUp_walk k fu hm
    rw [Function.iterate_succ_apply]
    refine ⟨f, ?_, ?_⟩
    · rw [p, Steps.position_nextUp w hw]
      push_cast
      ring
    · have := (abs_le.mp hstep).2
      push_cast
      linarith

/-- `k` steps down, the mirror of `nextUp_walk`. -/
theorem nextDown_walk : ∀ (k : ℕ) {w : UInt64}, Finite w → |value w| + k / 2 ^ 49 ≤ 4 →
    Finite (nextDown^[k] w) ∧ position (nextDown^[k] w) = position w - k ∧
      value w - k / 2 ^ 49 ≤ value (nextDown^[k] w)
  | 0, w, hw, _ => by simp [hw]
  | k + 1, w, hw, hb => by
    push_cast at hb
    have hk : (0 : ℝ) ≤ k / 2 ^ 49 := by positivity
    have h4 : |value w| ≤ 4 := by linarith [show (0 : ℝ) ≤ 1 / 2 ^ 49 by positivity]
    obtain ⟨-, fd⟩ := Library.Numerics.Polynomial.neighbors_finite hw
      (h4.trans_lt (by norm_num))
    have hstep : |value (nextDown w) - value w| ≤ 1 / 2 ^ 49 :=
      calc _ ≤ |value w| / 2 ^ 52 + 1 / 2 ^ 1074 := Library.Numerics.Polynomial.nextDown_dist hw
        _ ≤ 4 / 2 ^ 52 + 1 / 2 ^ 1074 := by gcongr
        _ ≤ 1 / 2 ^ 49 := by norm_num
    have hm : |value (nextDown w)| + k / 2 ^ 49 ≤ 4 := by
      have := abs_sub_abs_le_abs_sub (value (nextDown w)) (value w)
      linarith
    obtain ⟨f, p, v⟩ := nextDown_walk k fd hm
    rw [Function.iterate_succ_apply]
    refine ⟨f, ?_, ?_⟩
    · rw [p, Steps.position_nextDown w hw]
      push_cast
      ring
    · have := (abs_le.mp hstep).1
      push_cast
      linarith

theorem word_two : Finite (0x4000000000000000 : UInt64) ∧
    value (0x4000000000000000 : UInt64) = 2 := by
  have hs : Wasm.IEEE64.scaledValue 0x4000000000000000 = 2 ^ 1075 := by decide +kernel
  refine ⟨by unfold CodeLib.IEEE64.Finite; decide, ?_⟩
  simp only [CodeLib.IEEE64.value, hs]
  push_cast
  norm_num

theorem word_three : Finite (0x4008000000000000 : UInt64) ∧
    value (0x4008000000000000 : UInt64) = 3 := by
  have hs : Wasm.IEEE64.scaledValue 0x4008000000000000 = 3 * 2 ^ 1074 := by decide +kernel
  refine ⟨by unfold CodeLib.IEEE64.Finite; decide, ?_⟩
  simp only [CodeLib.IEEE64.value, hs]
  push_cast
  norm_num

theorem word_neg_two : Finite (0xC000000000000000 : UInt64) ∧
    value (0xC000000000000000 : UInt64) = -2 := by
  have hs : Wasm.IEEE64.scaledValue 0xC000000000000000 = -(2 ^ 1075) := by decide +kernel
  refine ⟨by unfold CodeLib.IEEE64.Finite; decide, ?_⟩
  simp only [CodeLib.IEEE64.value, hs]
  push_cast
  norm_num

theorem word_neg_three : Finite (0xC008000000000000 : UInt64) ∧
    value (0xC008000000000000 : UInt64) = -3 := by
  have hs : Wasm.IEEE64.scaledValue 0xC008000000000000 = -(3 * 2 ^ 1074) := by decide +kernel
  refine ⟨by unfold CodeLib.IEEE64.Finite; decide, ?_⟩
  simp only [CodeLib.IEEE64.value, hs]
  push_cast
  norm_num

/-- The lower end that `outward4` moves four steps down from a word within three steps of the
nearest-even rounding of `y`, for `|y| ≤ 1`, lies within `2^-46` below `y`. -/
theorem outward4_lower_close {w : Float} {y : ℝ} (hw : WithinSteps 3 y w.toBits)
    (hy : |y| ≤ 1) (h : (outward4 false w).status = 0) :
    y - 1 / 2 ^ 46 ≤ value (outward4 false w).value.toBits := by
  obtain ⟨f0, f1, f2, f3, f4, hv⟩ := outward4_bits h
  have hsound := (outward4_lower hw h).2
  obtain ⟨e, he⟩ : ∃ e, e = (outward4 false w).value.toBits := ⟨_, rfl⟩
  rw [← he] at hsound hv ⊢
  have fe : Finite e := hv ▸ f4
  have pe : position e = position w.toBits - 4 := by
    rw [hv, position_neighbor false f3, position_neighbor false f2, position_neighbor false f1,
      position_neighbor false f0]
    simp only [Bool.false_eq_true, ite_false]
    ring
  have hr := abs_le.mp hw.2
  have p2 : position (0xC000000000000000 : UInt64) = -0x4000000000000000 := by decide
  have hr2 : position (0xC000000000000000 : UInt64) ≤ position (roundNearestEven y) := by
    by_contra hc
    have := Steps.upper_of_position y _ word_neg_two.1 (lt_of_not_ge hc)
    rw [word_neg_two.2] at this
    linarith [(abs_le.mp hy).1]
  have p3 : position (0xC008000000000000 : UInt64) = -0x4008000000000000 := by decide
  have hce := value_le_of_position word_neg_three.1 fe (by rw [p3, pe]; omega)
  rw [word_neg_three.2] at hce
  have hmag : |value e| + (8 : ℕ) / 2 ^ 49 ≤ 4 := by
    have : |value e| ≤ 3 := abs_le.mpr ⟨by linarith, by linarith [(abs_le.mp hy).2]⟩
    push_cast
    linarith [show (8 : ℝ) / 2 ^ 49 ≤ 1 by norm_num]
  obtain ⟨fu, pu, vu⟩ := nextUp_walk 8 fe hmag
  have hyu := Steps.upper_of_position y _ fu (by rw [pu, pe]; push_cast; omega)
  push_cast at vu
  linarith

/-- The upper end that `outward4` moves four steps up lies within `2^-46` above `y`. -/
theorem outward4_upper_close {w : Float} {y : ℝ} (hw : WithinSteps 3 y w.toBits)
    (hy : |y| ≤ 1) (h : (outward4 true w).status = 0) :
    value (outward4 true w).value.toBits ≤ y + 1 / 2 ^ 46 := by
  obtain ⟨f0, f1, f2, f3, f4, hv⟩ := outward4_bits h
  have hsound := (outward4_upper hw h).2
  obtain ⟨e, he⟩ : ∃ e, e = (outward4 true w).value.toBits := ⟨_, rfl⟩
  rw [← he] at hsound hv ⊢
  have fe : Finite e := hv ▸ f4
  have pe : position e = position w.toBits + 4 := by
    rw [hv, position_neighbor true f3, position_neighbor true f2, position_neighbor true f1,
      position_neighbor true f0]
    simp only [ite_true]
    ring
  have hr := abs_le.mp hw.2
  have p2 : position (0x4000000000000000 : UInt64) = 0x4000000000000000 := by decide
  have hr2 : position (roundNearestEven y) ≤ position (0x4000000000000000 : UInt64) := by
    by_contra hc
    have := Steps.lower_of_position y _ word_two.1 (lt_of_not_ge hc)
    rw [word_two.2] at this
    linarith [(abs_le.mp hy).2]
  have p3 : position (0x4008000000000000 : UInt64) = 0x4008000000000000 := by decide
  have hec := value_le_of_position fe word_three.1 (by rw [p3, pe]; omega)
  rw [word_three.2] at hec
  have hmag : |value e| + (8 : ℕ) / 2 ^ 49 ≤ 4 := by
    have : |value e| ≤ 3 := abs_le.mpr ⟨by linarith [(abs_le.mp hy).1], by linarith⟩
    push_cast
    linarith [show (8 : ℝ) / 2 ^ 49 ≤ 1 by norm_num]
  obtain ⟨fu, pu, vu⟩ := nextDown_walk 8 fe hmag
  have hyu := Steps.lower_of_position y _ fu (by rw [pu, pe]; push_cast; omega)
  push_cast at vu
  linarith

/-- The lower end of an accepted `tanhI` lies within `2^-46` below `tanh` of the operand's lower
end. -/
theorem tanhI_lower_close {a : Interval} (fa : Finite a.lo.toBits) (h : (tanhI a).status = 0) :
    Real.tanh (value a.lo.toBits) - 1 / 2 ^ 46 ≤ value (tanhI a).lo.toBits := by
  unfold tanhI increasing4 at h ⊢
  obtain ⟨-, hl, -, he⟩ := join_accepted h
  rw [he]
  exact outward4_lower_close (Tanh.TanhMain.tanh_within_three _ fa) (abs_tanh_le_one _) hl

/-- The upper end of an accepted `tanhI` lies within `2^-46` above `tanh` of the operand's upper
end. -/
theorem tanhI_upper_close {a : Interval} (fa : Finite a.hi.toBits) (h : (tanhI a).status = 0) :
    value (tanhI a).hi.toBits ≤ Real.tanh (value a.hi.toBits) + 1 / 2 ^ 46 := by
  unfold tanhI increasing4 at h ⊢
  obtain ⟨-, -, hh, he⟩ := join_accepted h
  rw [he]
  exact outward4_upper_close (Tanh.TanhMain.tanh_within_three _ fa) (abs_tanh_le_one _) hh

#print axioms nextUp_walk
#print axioms nextDown_walk
#print axioms outward4_lower_close
#print axioms outward4_upper_close
#print axioms tanhI_lower_close
#print axioms tanhI_upper_close

end Library.Numerics.Interval
