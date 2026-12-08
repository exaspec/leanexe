module

public import Library.Numerics.Interval.Crown.Sound
public import Library.Numerics.LinearAlgebra.Interval.Accept
public import Library.Numerics.LinearAlgebra.Interval.Affine.Accept

@[expose] public section

/-!
The acceptance of one step of the backward pass.  `advance_accepts` shows that `advance` is
accepted when the coefficient intervals, the constant, and the magnitudes are moderate, and bounds
the new coefficients by the coefficient intervals' ends and the new constant by the old one plus
`2^861`.  `lowerEnd_abs` and `upperEnd_abs` bound the ends of exact interval dot products by the
magnitude, which the distance clauses of the interval dot product and the interval affine maps turn
into bounds of the computed ends.
-/

namespace Library.Numerics.Interval.Crown

open CodeLib.IEEE64 (value Finite)
open Library.Numerics.Bounds Library.Numerics.Interval Library.Numerics.Interval.Jets
open Library.Numerics.LinearAlgebra.Interval Library.Numerics.LinearAlgebra.Interval.Affine
open Library.Numerics.Interval.AffineForms Library.Numerics.Interval.Relaxation
open Library.Numerics.Polynomial.Rounding (u u_eq)
open Finset

set_option exponentiation.threshold 4096

theorem lowerEnd_abs {n : ℕ} (w l v : Fin n → ℝ) : |lowerEnd w l v| ≤ magnitude w l v := by
  unfold lowerEnd magnitude
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
  rw [abs_mul]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  split
  · exact le_max_left _ _
  · exact le_max_right _ _

theorem upperEnd_abs {n : ℕ} (w l v : Fin n → ℝ) : |upperEnd w l v| ≤ magnitude w l v := by
  unfold upperEnd magnitude
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
  rw [abs_mul]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  split
  · exact le_max_right _ _
  · exact le_max_left _ _

/-- An outward sum of finite floats of moderate magnitude is accepted, within a relative step. -/
theorem add_up_bound {a b : Float} (fa : Finite a.toBits) (fb : Finite b.toBits)
    (h : |value a.toBits| + |value b.toBits| ≤ 2 ^ 880) :
    (outAdd true a b).status = 0 ∧ Finite (outAdd true a b).value.toBits ∧
      |value (outAdd true a b).value.toBits| ≤
        (|value a.toBits| + |value b.toBits|) * (1 + 1 / 2 ^ 51) + 1 / 2 ^ 1074 := by
  have hs := abs_add_le (value a.toBits) (value b.toBits)
  have hu : u = 1 / 2 ^ 53 := u_eq
  have st := Cells.add_accepts true fa fb (by rw [hu]; nlinarith [abs_nonneg (value a.toBits +
    value b.toBits)])
  obtain ⟨-, -, f, -, d⟩ := Cells.add_step st
  refine ⟨st, f, ?_⟩
  have := abs_sub_abs_le_abs_sub (value (outAdd true a b).value.toBits)
    (value a.toBits + value b.toBits)
  have h1 : |value a.toBits + value b.toBits| / 2 ^ 51 ≤
      (|value a.toBits| + |value b.toBits|) / 2 ^ 51 := div_le_div_of_nonneg_right hs (by norm_num)
  nlinarith

/-- `advance` when every step is accepted. -/
theorem advance_eq {d : Float} {Q : IntervalVec} {B : Interval} {M : Array Float} {n : UInt64}
    (h1 : Q.status = 0) (h2 : B.status = 0) (h3 : allAccepted (offsets Q (mids Q n) n) n = true)
    (h4 : (intervalDot (LeanExe.build n fun j => bound (offsets Q (mids Q n) n)[j.toNat]!) M M).status
      = 0)
    (h5 : (outAdd true d B.hi).status = 0)
    (h6 : (outAdd true (outAdd true d B.hi).value
      (intervalDot (LeanExe.build n fun j => bound (offsets Q (mids Q n) n)[j.toNat]!) M M).hi).status
        = 0) :
    advance d Q B M n = ⟨0, (outAdd true (outAdd true d B.hi).value
      (intervalDot (LeanExe.build n fun j => bound (offsets Q (mids Q n) n)[j.toNat]!) M M).hi).value,
      mids Q n⟩ := by
  unfold advance
  simp only [h1, h2, beq_self_eq_true, Bool.and_self, ite_true, h3, h4, h5, h6]

/-- **The acceptance of `advance`.** -/
theorem advance_accepts {d : Float} {Q : IntervalVec} {B : Interval} {M : Array Float} {n : UInt64}
    {A : ℝ} (hn : n.toNat ≤ 256) (sQ : Q.status = 0) (sB : B.status = 0)
    (hQ : ∀ j < n.toNat, Finite Q.lo[j]!.toBits ∧ Finite Q.hi[j]!.toBits ∧ val Q.lo j ≤ val Q.hi j ∧
      |val Q.lo j| ≤ A ∧ |val Q.hi j| ≤ A) (hA0 : 0 ≤ A) (hA : A ≤ 2 ^ 400)
    (fB : Finite B.hi.toBits) (hB : |value B.hi.toBits| ≤ 2 ^ 860) (hMs : M.size = n.toNat)
    (hM : ∀ j < n.toNat, Finite M[j]!.toBits ∧ 0 ≤ val M j ∧ val M j ≤ 2 ^ 30)
    (fd : Finite d.toBits) (hd : |value d.toBits| ≤ 2 ^ 870) :
    (advance d Q B M n).status = 0 ∧ (∀ j < n.toNat, |val (advance d Q B M n).p j| ≤ A) ∧
      |value (advance d Q B M n).d.toBits| ≤ |value d.toBits| + 2 ^ 861 := by
  set p' := mids Q n with hp'
  set D := offsets Q p' n with hD
  have ep : ∀ j < n.toNat, p'[j]! = AffineForms.mid Q.lo[j]! Q.hi[j]! := fun j hj => by
    rw [hp', mids, LeanExe.Dialect.build_get hj, ofNat_toNat (hj.trans n.toNat_lt)]
  have eD : ∀ j < n.toNat, D[j]! = offset Q.lo[j]! Q.hi[j]! p'[j]! := fun j hj => by
    rw [hD, offsets, LeanExe.Dialect.build_get hj, ofNat_toNat (hj.trans n.toNat_lt)]
  have midf : ∀ j < n.toNat, Finite p'[j]!.toBits ∧ val Q.lo j ≤ val p' j ∧ val p' j ≤ val Q.hi j :=
    fun j hj => by
      obtain ⟨f1, f2, le, -, -⟩ := hQ j hj
      unfold val; rw [ep j hj]; exact mid_mem f1 f2 le
  have Dacc : ∀ j < n.toNat, D[j]!.status = 0 := fun j hj => by
    obtain ⟨f1, f2, le, b1, b2⟩ := hQ j hj
    obtain ⟨fm, m1, m2⟩ := midf j hj
    rw [eD j hj]
    refine offset_accepts f1 f2 fm m1 m2 ?_
    have := abs_le.mp b1; have := abs_le.mp b2
    unfold val at *
    linarith
  have hall : allAccepted D n = true := allAccepted_iff.mpr Dacc
  set e := LeanExe.build n fun j => bound D[j.toNat]! with he
  have ee : ∀ j < n.toNat, e[j]! = bound D[j]! := fun j hj => by
    rw [he, LeanExe.Dialect.build_get hj, ofNat_toNat (hj.trans n.toNat_lt)]
  have esize : e.size = n.toNat := by rw [he, LeanExe.Dialect.build_size]
  have ebd : ∀ j < n.toNat, Finite e[j]!.toBits ∧ 0 ≤ val e j ∧ val e j ≤ 2 ^ 402 := fun j hj => by
    have hs := Dacc j hj
    rw [eD j hj] at hs
    obtain ⟨-, -, -, -, fb, hb⟩ := offset_sound hs
    obtain ⟨fm, m1, m2⟩ := midf j hj
    have hnear := offset_near hs m1 m2
    obtain ⟨-, -, -, b1, b2⟩ := hQ j hj
    have := abs_le.mp b1; have := abs_le.mp b2
    have h0 := hb (val Q.lo j) le_rfl (m1.trans m2)
    unfold val at *
    rw [ee j hj, eD j hj]
    refine ⟨fb, (abs_nonneg _).trans h0, ?_⟩
    nlinarith
  -- the rounding term
  have hv : Valid e M M := ⟨by rw [hMs, esize], by rw [hMs, esize], fun j hj => by
    rw [esize] at hj
    exact ⟨(ebd j hj).1, (hM j hj).1, (hM j hj).1, le_rfl⟩⟩
  have hmag : magnitude (vec e.size e) (vec e.size M) (vec e.size M) ≤ 2 ^ 440 := by
    unfold magnitude vec
    simp only [max_self]
    rw [esize]
    calc ∑ i : Fin n.toNat, |value e[i.val]!.toBits| * |value M[i.val]!.toBits|
        ≤ ∑ _i : Fin n.toNat, (2 : ℝ) ^ 402 * 2 ^ 30 := by
          refine sum_le_sum fun i _ => ?_
          have b1 := ebd i i.isLt
          have b2 := hM i i.isLt
          unfold val at b1 b2
          rw [abs_of_nonneg b1.2.1, abs_of_nonneg b2.2.1]
          exact mul_le_mul b1.2.2 b2.2.2 b2.2.1 (by norm_num)
      _ = n.toNat * (2 ^ 402 * 2 ^ 30) := by simp
      _ ≤ 256 * (2 ^ 402 * 2 ^ 30) := by
          gcongr; exact_mod_cast hn
      _ ≤ 2 ^ 440 := by norm_num
  obtain ⟨sC, -, dC⟩ := intervalDot_accepts (by rw [esize]; omega) hv (hmag.trans (by norm_num))
  have fC : Finite (intervalDot e M M).hi.toBits := by
    obtain ⟨-, hc⟩ := intervalDot_sound (by rw [esize]; exact n.toNat_lt)
      (by rw [hMs]; exact n.toNat_lt) (by rw [hMs]; exact n.toNat_lt) sC
    exact (hc (vec e.size M) ⟨le_refl _, le_refl _⟩).2.2.1
  have hCb : |value (intervalDot e M M).hi.toBits| ≤ 2 ^ 442 := by
    have u1 := upperEnd_abs (vec e.size e) (vec e.size M) (vec e.size M)
    have := abs_sub_abs_le_abs_sub (value (intervalDot e M M).hi.toBits)
      (upperEnd (vec e.size e) (vec e.size M) (vec e.size M))
    have hes : (e.size : ℝ) ≤ 256 := by rw [esize]; exact_mod_cast hn
    have : (e.size : ℝ) * (magnitude (vec e.size e) (vec e.size M) (vec e.size M) / 2 ^ 49 +
        1 / 2 ^ 1071) ≤ 256 * (2 ^ 440 / 2 ^ 49 + 1) := by
      have hm0 : 0 ≤ magnitude (vec e.size e) (vec e.size M) (vec e.size M) := by
        unfold magnitude; positivity
      apply mul_le_mul hes _ (add_nonneg (div_nonneg hm0 (by norm_num)) (by norm_num)) (by norm_num)
      have : magnitude (vec e.size e) (vec e.size M) (vec e.size M) / 2 ^ 49 ≤ 2 ^ 440 / 2 ^ 49 :=
        div_le_div_of_nonneg_right hmag (by norm_num)
      have : (1 : ℝ) / 2 ^ 1071 ≤ 1 := by norm_num
      linarith
    have : (256 : ℝ) * (2 ^ 440 / 2 ^ 49 + 1) ≤ 2 ^ 441 := by norm_num
    linarith
  -- the two upward sums
  obtain ⟨ss, fs, bs1⟩ := add_up_bound fd fB (by linarith)
  obtain ⟨st, ft, bt⟩ := add_up_bound fs fC (by nlinarith [abs_nonneg (value d.toBits)])
  rw [advance_eq sQ sB hall sC ss st]
  refine ⟨rfl, fun j hj => ?_, ?_⟩
  · show |val p' j| ≤ A
    obtain ⟨-, m1, m2⟩ := midf j hj
    obtain ⟨-, -, -, b1, b2⟩ := hQ j hj
    rw [abs_le] at b1 b2 ⊢
    constructor <;> linarith
  · show |value (outAdd true (outAdd true d B.hi).value (intervalDot e M M).hi).value.toBits| ≤ _
    have e0 : (0 : ℝ) ≤ |value d.toBits| := abs_nonneg _
    nlinarith

end Library.Numerics.Interval.Crown
