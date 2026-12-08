module

public import Library.Numerics.Interval.Jets.TanhProof
public import Library.Numerics.Interval.Elementary.Accept
public import Library.Numerics.Polynomial.IntervalAccept

@[expose] public section

/-!
The distance of the value interval of a `tanh` jet from the exact range.  `tanhI` moves the binary64
`tanh` of each end, which lies within three positions of the nearest-even word of the exact value
(`tanh_within_three`), four positions outward, so each end lies within seven positions of that
word.  The words of `±2` bound the nearest-even word of a value of `[-1, 1]` in position
(`Steps.upper_of_position`, `Steps.lower_of_position`), so the end has magnitude at most 3, and
eight more steps in the opposite direction, each at most `4 / 2^52` there (`nextUp_dist`,
`nextDown_dist`), reach a word beyond the nearest-even word, which lies on the exact value's other
side.  The ends therefore lie within `8 · 4 / 2^52 = 2^-47` of `tanh` of the operand's ends, and
`clamp` to `[-1, 1]` only moves them inward.
-/

namespace Library.Numerics.Interval.Jets

open CodeLib.IEEE64 (value Finite)
open LeanExe.ProofKit Library.Numerics.Bounds Library.Numerics.Interval
open LeanExe.ProofKit.F64SignedRounding (position WithinSteps)
open LeanExe.ProofKit.F64Adjacent (nextUp nextDown)

set_option exponentiation.threshold 4096

/-- Up to eight steps up from a finite word of magnitude at most 3 stay finite, move the position
by the number of steps, and move the value by at most `4 / 2^52` each. -/
theorem steps_up (k : ℕ) (hk : k ≤ 8) {u : UInt64} (hu : Finite u) (hb : |value u| ≤ 3) :
    Finite (nextUp^[k] u) ∧ position (nextUp^[k] u) = position u + k ∧
      |value (nextUp^[k] u) - value u| ≤ k * (4 / 2 ^ 52) := by
  induction k with
  | zero => simp [hu]
  | succ k ih =>
    obtain ⟨f, p, d⟩ := ih (by omega)
    rw [Function.iterate_succ_apply']
    have hk' : (k : ℝ) ≤ 8 := by exact_mod_cast (show k ≤ 8 by omega)
    have hx : |value (nextUp^[k] u)| ≤ 3 + 8 * (4 / 2 ^ 52) := by
      have := abs_sub_abs_le_abs_sub (value (nextUp^[k] u)) (value u)
      have : (k : ℝ) * (4 / 2 ^ 52) ≤ 8 * (4 / 2 ^ 52) := by nlinarith
      linarith
    have hfin := (Library.Numerics.Polynomial.neighbors_finite f
      (hx.trans_lt (by norm_num))).1
    refine ⟨hfin, by rw [Steps.position_nextUp _ f, p]; push_cast; ring, ?_⟩
    have hs := Library.Numerics.Polynomial.nextUp_dist f
    have hs' : |value (nextUp^[k] u)| / 2 ^ 52 + 1 / 2 ^ 1074 ≤ 4 / 2 ^ 52 := by
      have : |value (nextUp^[k] u)| / 2 ^ 52 ≤ (3 + 8 * (4 / 2 ^ 52)) / 2 ^ 52 :=
        div_le_div_of_nonneg_right hx (by norm_num)
      have : (3 + 8 * (4 / 2 ^ 52) : ℝ) / 2 ^ 52 + 1 / 2 ^ 1074 ≤ 4 / 2 ^ 52 := by norm_num
      linarith
    have := abs_sub_le (value (nextUp (nextUp^[k] u))) (value (nextUp^[k] u)) (value u)
    push_cast
    linarith

/-- Up to eight steps down from a finite word of magnitude at most 3, as `steps_up`. -/
theorem steps_down (k : ℕ) (hk : k ≤ 8) {u : UInt64} (hu : Finite u) (hb : |value u| ≤ 3) :
    Finite (nextDown^[k] u) ∧ position (nextDown^[k] u) = position u - k ∧
      |value (nextDown^[k] u) - value u| ≤ k * (4 / 2 ^ 52) := by
  induction k with
  | zero => simp [hu]
  | succ k ih =>
    obtain ⟨f, p, d⟩ := ih (by omega)
    rw [Function.iterate_succ_apply']
    have hk' : (k : ℝ) ≤ 8 := by exact_mod_cast (show k ≤ 8 by omega)
    have hx : |value (nextDown^[k] u)| ≤ 3 + 8 * (4 / 2 ^ 52) := by
      have := abs_sub_abs_le_abs_sub (value (nextDown^[k] u)) (value u)
      have : (k : ℝ) * (4 / 2 ^ 52) ≤ 8 * (4 / 2 ^ 52) := by nlinarith
      linarith
    have hfin := (Library.Numerics.Polynomial.neighbors_finite f
      (hx.trans_lt (by norm_num))).2
    refine ⟨hfin, by rw [Steps.position_nextDown _ f, p]; push_cast; ring, ?_⟩
    have hs := Library.Numerics.Polynomial.nextDown_dist f
    have hs' : |value (nextDown^[k] u)| / 2 ^ 52 + 1 / 2 ^ 1074 ≤ 4 / 2 ^ 52 := by
      have : |value (nextDown^[k] u)| / 2 ^ 52 ≤ (3 + 8 * (4 / 2 ^ 52)) / 2 ^ 52 :=
        div_le_div_of_nonneg_right hx (by norm_num)
      have : (3 + 8 * (4 / 2 ^ 52) : ℝ) / 2 ^ 52 + 1 / 2 ^ 1074 ≤ 4 / 2 ^ 52 := by norm_num
      linarith
    have := abs_sub_le (value (nextDown (nextDown^[k] u))) (value (nextDown^[k] u)) (value u)
    push_cast
    linarith

theorem word_neg_two7 : Finite (0xC000000000000007 : UInt64) ∧
    value (0xC000000000000007 : UInt64) = -(2 + 7 / 2 ^ 51) ∧
    position (0xC000000000000007 : UInt64) = -0x4000000000000007 := by
  have hs : Wasm.IEEE64.scaledValue 0xC000000000000007 = -((2 ^ 52 + 7) * 2 ^ 1023) := by
    decide +kernel
  refine ⟨by unfold CodeLib.IEEE64.Finite; decide, ?_, by decide⟩
  simp only [CodeLib.IEEE64.value, hs]
  push_cast
  norm_num

theorem word_two7 : Finite (0x4000000000000007 : UInt64) ∧
    value (0x4000000000000007 : UInt64) = 2 + 7 / 2 ^ 51 ∧
    position (0x4000000000000007 : UInt64) = 0x4000000000000007 := by
  have hs : Wasm.IEEE64.scaledValue 0x4000000000000007 = (2 ^ 52 + 7) * 2 ^ 1023 := by
    decide +kernel
  refine ⟨by unfold CodeLib.IEEE64.Finite; decide, ?_, by decide⟩
  simp only [CodeLib.IEEE64.value, hs]
  push_cast
  norm_num

theorem word_neg_two : Finite (0xC000000000000000 : UInt64) ∧
    value (0xC000000000000000 : UInt64) = -2 ∧
    position (0xC000000000000000 : UInt64) = -0x4000000000000000 := by
  have hs : Wasm.IEEE64.scaledValue 0xC000000000000000 = -(2 ^ 52 * 2 ^ 1023) := by
    decide +kernel
  refine ⟨by unfold CodeLib.IEEE64.Finite; decide, ?_, by decide⟩
  simp only [CodeLib.IEEE64.value, hs]
  push_cast
  norm_num

theorem word_two : Finite (0x4000000000000000 : UInt64) ∧
    value (0x4000000000000000 : UInt64) = 2 ∧
    position (0x4000000000000000 : UInt64) = 0x4000000000000000 := by
  have hs : Wasm.IEEE64.scaledValue 0x4000000000000000 = 2 ^ 52 * 2 ^ 1023 := by
    decide +kernel
  refine ⟨by unfold CodeLib.IEEE64.Finite; decide, ?_, by decide⟩
  simp only [CodeLib.IEEE64.value, hs]
  push_cast
  norm_num

/-- The nearest-even word of a value of `[-1, 1]` lies between the words of `-2` and `2` in
position. -/
theorem reference_between {y : ℝ} (hy : |y| ≤ 1) :
    -0x4000000000000000 ≤ position (F64SignedRounding.roundNearestEven y) ∧
      position (F64SignedRounding.roundNearestEven y) ≤ 0x4000000000000000 := by
  obtain ⟨f1, v1, p1⟩ := word_neg_two
  obtain ⟨f2, v2, p2⟩ := word_two
  have hy2 := abs_le.mp hy
  constructor
  · by_contra hc
    have := Steps.upper_of_position y _ f1 (by rw [p1]; omega)
    rw [v1] at this
    linarith
  · by_contra hc
    have := Steps.lower_of_position y _ f2 (by rw [p2]; omega)
    rw [v2] at this
    linarith

/-- Four steps of `neighbor` move the position by four. -/
theorem position_neighbor4 (up : Bool) {w : UInt64} (f1 : Finite w)
    (f2 : Finite (F64Outward.neighbor up w))
    (f3 : Finite (F64Outward.neighbor up (F64Outward.neighbor up w)))
    (f4 : Finite (F64Outward.neighbor up (F64Outward.neighbor up (F64Outward.neighbor up w)))) :
    position (F64Outward.neighbor up (F64Outward.neighbor up (F64Outward.neighbor up
      (F64Outward.neighbor up w)))) = position w + 4 * (if up then 1 else -1) := by
  rw [position_neighbor up f4, position_neighbor up f3, position_neighbor up f2,
    position_neighbor up f1]
  ring

/-- The lower end of an accepted `tanhI` lies within `2^-47` below `tanh` of the operand's finite
lower end. -/
theorem tanhI_lo_near {a : Interval} (fa : Finite a.lo.toBits) (h : (tanhI a).status = 0) :
    Real.tanh (value a.lo.toBits) - 1 / 2 ^ 47 ≤ value (tanhI a).lo.toBits := by
  unfold tanhI increasing4 at h ⊢
  obtain ⟨-, hl, -, he⟩ := join_accepted h
  rw [he]
  dsimp only
  have hw : WithinSteps 3 (Real.tanh (value a.lo.toBits)) (Float64.Tanh.tanh a.lo).toBits :=
    Float64.Tanh.TanhMain.tanh_within_three _ fa
  obtain ⟨f1, f2, f3, f4, f5, hv⟩ := outward4_bits hl
  have hy := abs_tanh_le_one (value a.lo.toBits)
  have hy2 := abs_le.mp hy
  have side := (outward4_lower hw hl).2
  obtain ⟨e, he_def⟩ : ∃ e, e = (outward4 false (Float64.Tanh.tanh a.lo)).value.toBits :=
    ⟨_, rfl⟩
  rw [← he_def] at side ⊢
  have pe : position e = position (Float64.Tanh.tanh a.lo).toBits - 4 := by
    rw [he_def, hv, position_neighbor4 false f1 f2 f3 f4]
    simp only [Bool.false_eq_true, ite_false]
    ring
  have fe : Finite e := by rw [he_def, hv]; exact f5
  have hr := reference_between hy
  have hwr := abs_le.mp hw.2
  obtain ⟨g1, v1, p1⟩ := word_neg_two7
  have low : value (0xC000000000000007 : UInt64) ≤ value e :=
    value_le_of_position g1 fe (by rw [p1, pe]; omega)
  rw [v1] at low
  have hbe : |value e| ≤ 3 := by
    rw [abs_le]; constructor <;> linarith
  obtain ⟨fb, pb, db⟩ := steps_up 8 le_rfl fe hbe
  have up := Steps.upper_of_position (Real.tanh (value a.lo.toBits)) _ fb
    (by rw [pb, pe]; push_cast; omega)
  have e8 : ((8 : ℕ) : ℝ) * (4 / 2 ^ 52) = 1 / 2 ^ 47 := by norm_num
  rw [e8, abs_le] at db
  linarith [db.1, db.2]

/-- The upper end of an accepted `tanhI` lies within `2^-47` above `tanh` of the operand's finite
upper end. -/
theorem tanhI_hi_near {a : Interval} (fa : Finite a.hi.toBits) (h : (tanhI a).status = 0) :
    value (tanhI a).hi.toBits ≤ Real.tanh (value a.hi.toBits) + 1 / 2 ^ 47 := by
  unfold tanhI increasing4 at h ⊢
  obtain ⟨-, -, hh, he⟩ := join_accepted h
  rw [he]
  dsimp only
  have hw : WithinSteps 3 (Real.tanh (value a.hi.toBits)) (Float64.Tanh.tanh a.hi).toBits :=
    Float64.Tanh.TanhMain.tanh_within_three _ fa
  obtain ⟨f1, f2, f3, f4, f5, hv⟩ := outward4_bits hh
  have hy := abs_tanh_le_one (value a.hi.toBits)
  have hy2 := abs_le.mp hy
  have side := (outward4_upper hw hh).2
  obtain ⟨e, he_def⟩ : ∃ e, e = (outward4 true (Float64.Tanh.tanh a.hi)).value.toBits :=
    ⟨_, rfl⟩
  rw [← he_def] at side ⊢
  have pe : position e = position (Float64.Tanh.tanh a.hi).toBits + 4 := by
    rw [he_def, hv, position_neighbor4 true f1 f2 f3 f4]
    simp only [ite_true]
    ring
  have fe : Finite e := by rw [he_def, hv]; exact f5
  have hr := reference_between hy
  have hwr := abs_le.mp hw.2
  obtain ⟨g1, v1, p1⟩ := word_two7
  have high : value e ≤ value (0x4000000000000007 : UInt64) :=
    value_le_of_position fe g1 (by rw [p1, pe]; omega)
  rw [v1] at high
  have hbe : |value e| ≤ 3 := by
    rw [abs_le]; constructor <;> linarith
  obtain ⟨fb, pb, db⟩ := steps_down 8 le_rfl fe hbe
  have dn := Steps.lower_of_position (Real.tanh (value a.hi.toBits)) _ fb
    (by rw [pb, pe]; push_cast; omega)
  have e8 : ((8 : ℕ) : ℝ) * (4 / 2 ^ 52) = 1 / 2 ^ 47 := by norm_num
  rw [e8, abs_le] at db
  linarith [db.1, db.2]

/-- The value interval of an accepted `tanh` jet lies within `2^-47` of `tanh` of the operand's
finite ends. -/
theorem tanhVal_near {v : Interval} (fl : Finite v.lo.toBits) (fh : Finite v.hi.toBits)
    (h : (tanhVal v).status = 0) :
    Real.tanh (value v.lo.toBits) - 1 / 2 ^ 47 ≤ lo (tanhVal v) ∧
      hi (tanhVal v) ≤ Real.tanh (value v.hi.toBits) + 1 / 2 ^ 47 := by
  obtain ⟨st, -⟩ := clamp_sound h
  have l1 := tanhI_lo_near fl st
  have h1 := tanhI_hi_near fh st
  have hfin : Finite (tanhI v).lo.toBits ∧ Finite (tanhI v).hi.toBits := by
    have st' := st
    unfold tanhI increasing4 at st' ⊢
    obtain ⟨-, hl, hh, he⟩ := join_accepted st'
    rw [he]
    obtain ⟨-, -, -, -, a5, av⟩ := outward4_bits hl
    obtain ⟨-, -, -, -, b5, bv⟩ := outward4_bits hh
    exact ⟨by rw [av]; exact a5, by rw [bv]; exact b5⟩
  unfold tanhVal clamp lo hi
  rw [ite_eq_left (by simp [st, (finite_iff _).mpr neg_one_lit.1, (finite_iff _).mpr one_value.1])]
  dsimp only
  obtain ⟨-, vm⟩ := fmax_value hfin.1 neg_one_lit.1
  obtain ⟨-, vn⟩ := fmin_value hfin.2 one_value.1
  rw [vm, vn]
  exact ⟨l1.trans (le_max_left _ _), (min_le_left _ _).trans h1⟩

end Library.Numerics.Interval.Jets
