module

public import Library.Numerics.Integration.Fourier.Proof
public import Library.Numerics.Integration.Accept
public import Library.Numerics.Polynomial.IntervalAccept
public import Library.Numerics.Interval.Elementary.Accept
public import Library.Numerics.Fourier.Twiddle
public import LeanExe.ProofKit.F64DivBounds

@[expose] public section

/-!
Acceptance of the Fourier coefficients.  The polynomial library's `Bounded I B` states that an
interval is accepted with finite ends at most `B` in magnitude, and its `mul_bounded`,
`add_bounded`, and `sub_bounded` propagate such bounds through the arithmetic.  `div_point_bounded`
adds the quotient by a point `L > 0`, `mid_bounded` the midpoint that `sinI` and `cosI` evaluate,
and `cosI_bounded` and `sinI_bounded` the enclosures of the cosine and the sine, which are
accepted with ends in `[-1, 1]` for every operand that contains a point and is at most `2^800`
in magnitude.  With these, every interval that `modeCoeff` computes is accepted for
`2^-400 ≤ L ≤ 2^400` and cells' intervals at most `2^400` in magnitude (`modeCoeff_accepts`).
-/

namespace Library.Numerics.Integration.Fourier

open Library.Numerics.Bounds Library.Numerics.Interval Library.Numerics.Float64
open Library.Numerics.Integration Library.Numerics.LinearAlgebra.Interval
open Library.Numerics.Polynomial Library.Numerics.Polynomial.Rounding
open LeanExe.ProofKit LeanExe.ProofKit.F64Adjacent
open CodeLib.IEEE64 (value Finite)
open MeasureTheory

set_option exponentiation.threshold 4096

/-! ### Division by a point -/

theorem scaledMagnitude_ne_zero {L : Float} (hp : 0 < value L.toBits) :
    Wasm.IEEE64.scaledMagnitude L.toBits ≠ 0 := by
  intro h0
  have := F64DivBounds.quotient_abs_scaled L.toBits L.toBits
  rw [div_self hp.ne', abs_one, h0, Nat.cast_zero, div_zero] at this
  exact one_ne_zero this

/-- The quotient of a bounded interval by a point `L > 0` is accepted and bounded when the rounded
quotients stay below `2^900`. -/
theorem div_point_bounded {A : Interval} {W : ℝ} {L : Float} (hA : Bounded A W)
    (hL : Finite L.toBits) (hp : 0 < value L.toBits)
    (h : (1 + u) * (W / value L.toBits) + η < 2 ^ 900) :
    Bounded (div A (point L))
      (((1 + u) * (W / value L.toBits) + η) * (1 + 1 / 2 ^ 52) + 1 / 2 ^ 1074) := by
  obtain ⟨sA, fAl, fAh, bAl, bAh⟩ := hA
  have hu := u_nonneg
  have hη := η_nonneg
  have hW : 0 ≤ W := (abs_nonneg _).trans bAl
  have hb0 := scaledMagnitude_ne_zero hp
  have hlt : (0 : Float) < L := (lt_iff_value zero_value.1 hL).mpr (by rw [zero_value.2]; exact hp)
  have e : div A (point L) = divCore A ⟨0, L, L⟩ := by
    rw [point_eq_of hL]
    simp only [div, hlt, ite_true]
  have corner : ∀ p : Float, Finite p.toBits → |value p.toBits| ≤ W →
      Finite (Wasm.IEEE64.div p.toBits L.toBits) ∧
        (∀ up, Finite (F64Outward.neighbor up (Wasm.IEEE64.div p.toBits L.toBits)) ∧
          |value (F64Outward.neighbor up (Wasm.IEEE64.div p.toBits L.toBits))| ≤
            ((1 + u) * (W / value L.toBits) + η) * (1 + 1 / 2 ^ 52) + 1 / 2 ^ 1074) := by
    intro p fp bp
    have hq : |value p.toBits / value L.toBits| ≤ W / value L.toBits := by
      rw [abs_div, abs_of_pos hp]
      exact div_le_div_of_nonneg_right bp hp.le
    have hT : |value p.toBits / value L.toBits| < 2 ^ 1022 := by
      have : W / value L.toBits ≤ (1 + u) * (W / value L.toBits) := by
        nlinarith [div_nonneg hW hp.le]
      linarith [show (2 : ℝ) ^ 900 < 2 ^ 1022 by norm_num]
    obtain ⟨fm, em⟩ := F64DivBounds.div_real_mixed _ _ fp hL hb0 hT
    have hm : |value (Wasm.IEEE64.div p.toBits L.toBits)| ≤ (1 + u) * (W / value L.toBits) + η := by
      have := abs_sub_abs_le_abs_sub (value (Wasm.IEEE64.div p.toBits L.toBits))
        (value p.toBits / value L.toBits)
      have := mul_le_mul_of_nonneg_left hq hu
      simp only [u, η] at *
      linarith
    exact ⟨fm, fun up => neighbor_bound up fm hm h⟩
  have c1 := corner A.lo fAl bAl
  have c2 := corner A.hi fAh bAh
  have hL0 : value L.toBits ≠ 0 := hp.ne'
  have hs : (divCore A ⟨0, L, L⟩).status = 0 := by
    rw [divCore_status]
    refine ⟨sA, rfl, fAl, fAh, hL, hL, hL0, hL0, ?_⟩
    simp only [List.forall_mem_cons, List.mem_nil_iff, false_implies, implies_true, and_true]
    exact ⟨⟨⟨c1.1, (c1.2 false).1, (c1.2 true).1⟩, ⟨c1.1, (c1.2 false).1, (c1.2 true).1⟩⟩,
      ⟨⟨c2.1, (c2.2 false).1, (c2.2 true).1⟩, ⟨c2.1, (c2.2 false).1, (c2.2 true).1⟩⟩⟩
  rw [e]
  have hs' := hs
  unfold divCore at hs'
  obtain ⟨-, hl, hh⟩ := (join_status _ _ _).mp hs'
  obtain ⟨el, eh⟩ := join_fields hs'
  obtain ⟨fl, vl, -⟩ := divEnd_lower hl
  obtain ⟨fh, vh, -⟩ := divEnd_upper hh
  refine ⟨hs, ?_, ?_, ?_, ?_⟩
  · unfold divCore; rw [el]; exact fl
  · unfold divCore; rw [eh]; exact fh
  · unfold divCore; rw [el, vl]
    exact abs_min4 (c1.2 false).2 (c1.2 false).2 (c2.2 false).2 (c2.2 false).2
  · unfold divCore; rw [eh, vh]
    exact abs_max4 (c1.2 true).2 (c1.2 true).2 (c2.2 true).2 (c2.2 true).2

/-! ### The midpoint -/

/-- `mid a` is finite and at most `3 M + 1` in magnitude for finite ends at most `M ≤ 2^1000`. -/
theorem mid_bounded {a : Interval} {M : ℝ} (hlo : Finite a.lo.toBits) (hhi : Finite a.hi.toBits)
    (bl : |value a.lo.toBits| ≤ M) (bh : |value a.hi.toBits| ≤ M) (hM : M ≤ 2 ^ 1000) :
    Finite (mid a).toBits ∧ |value (mid a).toBits| ≤ 3 * M + 1 := by
  obtain ⟨fh, vh⟩ := half_value
  have hu : u = 1 / 2 ^ 53 := u_eq
  have hη : η = 1 / 2 ^ 1075 := η_eq
  have hM0 : 0 ≤ M := (abs_nonneg _).trans bl
  have fd : Finite (a.hi - a.lo).toBits := fsub_finite hhi hlo (by
    simp only [v]
    have := abs_sub (value a.hi.toBits) (value a.lo.toBits)
    linarith [show (2 : ℝ) ^ 1000 + 2 ^ 1000 < 2 ^ 1024 - 2 ^ 970 by norm_num])
  have ed := fsub_rel hhi hlo fd
  simp only [v] at ed
  have bd : |value (a.hi - a.lo).toBits| ≤ 2 * M * (1 + u) := by
    have := abs_sub_abs_le_abs_sub (value (a.hi - a.lo).toBits)
      (value a.hi.toBits - value a.lo.toBits)
    have h2 := abs_sub (value a.hi.toBits) (value a.lo.toBits)
    have := mul_le_mul_of_nonneg_left h2 u_nonneg
    nlinarith
  have fp : Finite ((a.hi - a.lo) * 0.5).toBits := fmul_finite fd fh (by
    simp only [v]; rw [vh, abs_mul]; rw [hu] at bd; norm_num
    nlinarith)
  have ep := fmul_rel fd fh fp
  simp only [v] at ep
  rw [vh] at ep
  have bp : |value ((a.hi - a.lo) * 0.5).toBits| ≤ M * (1 + u) * (1 + u) + η := by
    have := abs_sub_abs_le_abs_sub (value ((a.hi - a.lo) * 0.5).toBits)
      (value (a.hi - a.lo).toBits * (1 / 2))
    rw [abs_mul, show |(1 : ℝ) / 2| = 1 / 2 by norm_num] at this ep
    have := mul_le_mul_of_nonneg_left bd u_nonneg
    nlinarith [u_nonneg]
  have fs : Finite (mid a).toBits := fadd_finite hlo fp (by
    simp only [v]
    have := abs_add_le (value a.lo.toBits) (value ((a.hi - a.lo) * 0.5).toBits)
    rw [hu, hη] at bp
    nlinarith [show (2 : ℝ) ^ 1000 * 3 < 2 ^ 1024 - 2 ^ 970 by norm_num])
  refine ⟨fs, ?_⟩
  have es := fadd_rel hlo fp fs
  simp only [v] at es
  show |value (a.lo + (a.hi - a.lo) * 0.5).toBits| ≤ 3 * M + 1
  have := abs_sub_abs_le_abs_sub (value (a.lo + (a.hi - a.lo) * 0.5).toBits)
    (value a.lo.toBits + value ((a.hi - a.lo) * 0.5).toBits)
  have := abs_add_le (value a.lo.toBits) (value ((a.hi - a.lo) * 0.5).toBits)
  have := mul_le_mul_of_nonneg_left this u_nonneg
  rw [hu, hη] at *
  nlinarith

/-! ### Outward steps of bounded values -/

/-- The bound of a rounded sum or difference of values at most `A` and `B` in magnitude, moved
one step outward. -/
noncomputable abbrev stepBound (A B : ℝ) : ℝ := (1 + u) * (A + B) * (1 + 1 / 2 ^ 52) + 1 / 2 ^ 1074

theorem outSub_bounded (up : Bool) {x y : Float} {A B : ℝ} (fx : Finite x.toBits)
    (fy : Finite y.toBits) (bx : |value x.toBits| ≤ A) (hy : |value y.toBits| ≤ B)
    (h : (1 + u) * (A + B) < 2 ^ 900) :
    (outSub up x y).status = 0 ∧ Finite (outSub up x y).value.toBits ∧
      |value (outSub up x y).value.toBits| ≤ stepBound A B := by
  obtain ⟨hs, fl, fh, bl, bh⟩ := sub_bounded (P := ⟨0, x, x⟩) (Q := ⟨0, y, y⟩)
    ⟨rfl, fx, fx, bx, bx⟩ ⟨rfl, fy, fy, hy, hy⟩ h
  simp only [sub] at hs fl fh bl bh
  obtain ⟨-, hl, hh⟩ := (join_status _ _ _).mp hs
  obtain ⟨el, eh⟩ := join_fields hs
  cases up
  · rw [el] at fl bl; exact ⟨hl, fl, bl⟩
  · rw [eh] at fh bh; exact ⟨hh, fh, bh⟩

theorem outAdd_bounded (up : Bool) {x y : Float} {A B : ℝ} (fx : Finite x.toBits)
    (fy : Finite y.toBits) (bx : |value x.toBits| ≤ A) (hy : |value y.toBits| ≤ B)
    (h : (1 + u) * (A + B) < 2 ^ 900) :
    (outAdd up x y).status = 0 ∧ Finite (outAdd up x y).value.toBits ∧
      |value (outAdd up x y).value.toBits| ≤ stepBound A B := by
  obtain ⟨hs, fl, fh, bl, bh⟩ := add_bounded (P := ⟨0, x, x⟩) (Q := ⟨0, y, y⟩)
    ⟨rfl, fx, fx, bx, bx⟩ ⟨rfl, fy, fy, hy, hy⟩ h
  simp only [add] at hs fl fh bl bh
  obtain ⟨-, hl, hh⟩ := (join_status _ _ _).mp hs
  obtain ⟨el, eh⟩ := join_fields hs
  cases up
  · rw [el] at fl bl; exact ⟨hl, fl, bl⟩
  · rw [eh] at fh bh; exact ⟨hh, fh, bh⟩

/-- `outward2` of a word within one step of a number of magnitude at most 1 is accepted, finite,
and at most 2 in magnitude. -/
theorem outward2_unit (up : Bool) {w : Float} {y : ℝ}
    (hw : LeanExe.ProofKit.F64SignedRounding.WithinSteps 1 y w.toBits) (hy : |y| ≤ 1) :
    (outward2 up w).status = 0 ∧ Finite (outward2 up w).value.toBits ∧
      |value (outward2 up w).value.toBits| ≤ 2 := by
  have hs : (outward2 up w).status = 0 :=
    outward2_accepted_of (n := 1) (by norm_num) hw (hy.trans (by norm_num))
  have f0 := Library.Numerics.Fourier.finite_of_within y w.toBits hw hy
  have b0 : |value w.toBits| ≤ 1 + 5 / 2 ^ 53 := by
    have := Library.Numerics.Fourier.within_abs y w.toBits hw hy
    have := abs_sub_abs_le_abs_sub (value w.toBits) y
    linarith
  have e1 : (endpoint up w).status = 0 := by
    unfold outward2 at hs
    by_contra hne
    simp [hne] at hs
  obtain ⟨-, n1, v1⟩ := endpoint_bits e1
  have hs' := hs
  unfold outward2 at hs'
  simp only [beq_iff_eq.mpr e1, ite_true] at hs'
  obtain ⟨-, n2, v2⟩ := endpoint_bits hs'
  have eo : (outward2 up w).value = (endpoint up (endpoint up w).value).value := by
    unfold outward2; simp only [beq_iff_eq.mpr e1, ite_true]
  have c1 := neighbor_bound up f0 b0 (by norm_num)
  have c2 := neighbor_bound up c1.1 c1.2 (by norm_num)
  have ev : (outward2 up w).value.toBits =
      F64Outward.neighbor up (F64Outward.neighbor up w.toBits) := by
    rw [eo, v2, v1]
  refine ⟨hs, by rw [ev]; exact c2.1, ?_⟩
  rw [ev]
  exact c2.2.trans (by norm_num)

/-! ### Sine and cosine -/

/-- `lipschitz` on an interval at most `T ≤ 2^800` in magnitude, at its midpoint, with a value
within one step of a number of magnitude at most 1, is accepted with finite ends. -/
theorem lipschitz_accepts {a : Interval} {T : ℝ} (ha : Bounded a T) (hT : T ≤ 2 ^ 800) {y : ℝ}
    (hy : |y| ≤ 1) {fm : Float} (hw : LeanExe.ProofKit.F64SignedRounding.WithinSteps 1 y fm.toBits) :
    (lipschitz a (mid a) fm).status = 0 ∧ Finite (lipschitz a (mid a) fm).lo.toBits ∧
      Finite (lipschitz a (mid a) fm).hi.toBits := by
  obtain ⟨sa, fl, fh, bl, bh⟩ := ha
  have hT0 : 0 ≤ T := (abs_nonneg _).trans bl
  obtain ⟨fm', bm⟩ := mid_bounded fl fh bl bh (hT.trans (by norm_num))
  have hu : u = 1 / 2 ^ 53 := u_eq
  have hc : (1 + u) * (T + (3 * T + 1)) < 2 ^ 900 := by rw [hu]; nlinarith
  obtain ⟨u1, uf, ub⟩ := outSub_bounded true fh fm' bh bm hc
  have hc' : (1 + u) * ((3 * T + 1) + T) < 2 ^ 900 := by rw [hu]; nlinarith
  obtain ⟨d1, df, db⟩ := outSub_bounded true fm' fl bm bl hc'
  set R := stepBound T (3 * T + 1) with hR
  have hR' : stepBound (3 * T + 1) T = R := by rw [hR]; simp only [stepBound]; ring
  rw [hR'] at db
  obtain ⟨rf, rv⟩ := fmax_value uf df
  have rb : |value (fmax (outSub true a.hi (mid a)).value (outSub true (mid a) a.lo).value).toBits| ≤ R := by
    rw [rv, abs_le]
    rw [abs_le] at ub db
    constructor
    · exact ub.1.trans (le_max_left _ _)
    · exact max_le ub.2 db.2
  have hr : (reach a (mid a)).status = 0 ∧
      (reach a (mid a)).value = fmax (outSub true a.hi (mid a)).value (outSub true (mid a) a.lo).value := by
    unfold reach
    simp only [beq_iff_eq.mpr u1, beq_iff_eq.mpr d1, Bool.and_self, ite_true, and_self]
  obtain ⟨l1, lf, lb⟩ := outward2_unit false hw hy
  obtain ⟨h1, hf, hb⟩ := outward2_unit true hw hy
  rw [← hr.2] at rf rb
  have hRb : R ≤ 2 ^ 803 := by
    rw [hR]; simp only [stepBound]; rw [hu]; nlinarith
  have hcl : (1 + u) * (2 + R) < 2 ^ 900 := by rw [hu]; nlinarith
  obtain ⟨o1, of1, -⟩ := outSub_bounded false lf rf lb rb hcl
  obtain ⟨o2, of2, -⟩ := outAdd_bounded true hf rf hb rb hcl
  have hj : (lipschitz a (mid a) fm) = ⟨0, (outSub false (outward2 false fm).value (reach a (mid a)).value).value,
      (outAdd true (outward2 true fm).value (reach a (mid a)).value).value⟩ := by
    unfold lipschitz
    simp only [beq_iff_eq.mpr hr.1, beq_iff_eq.mpr l1, beq_iff_eq.mpr h1, Bool.and_self, ite_true]
    simp [join, sa, o1, o2]
  rw [hj]
  exact ⟨rfl, of1, of2⟩

theorem neg_one_value : Finite (-1.0 : Float).toBits ∧ value (-1.0 : Float).toBits = -1 := by
  have hb : (-1.0 : Float).toBits = 0xBFF0000000000000 := by decide +kernel
  have hs : Wasm.IEEE64.scaledValue 0xBFF0000000000000 = -2 ^ 1074 := by decide +kernel
  refine ⟨?_, ?_⟩
  · rw [hb]; unfold CodeLib.IEEE64.Finite; decide +kernel
  · simp only [hb, value, hs]; push_cast; norm_num

/-- `clamp X (-1) 1` of an accepted `X` with finite ends is accepted, and when it contains a
number of magnitude at most 1 its ends lie in `[-1, 1]`. -/
theorem clamp_unit {X : Interval} (hs : X.status = 0) (fl : Finite X.lo.toBits)
    (fh : Finite X.hi.toBits) :
    (clamp X (-1.0) 1.0).status = 0 ∧
      ∀ y, Contains (clamp X (-1.0) 1.0) y → |y| ≤ 1 → Bounded (clamp X (-1.0) 1.0) 1 := by
  obtain ⟨fn, vn⟩ := neg_one_value
  obtain ⟨fo, vo⟩ := one_value
  have e : clamp X (-1.0) 1.0 = ⟨0, fmax X.lo (-1.0), fmin X.hi 1.0⟩ := by
    unfold clamp
    rw [(Library.Numerics.Interval.finite_iff _).mpr fn, (Library.Numerics.Interval.finite_iff _).mpr fo,
      beq_iff_eq.mpr hs]
    rfl
  rw [e]
  refine ⟨rfl, fun y hy hy1 => ?_⟩
  obtain ⟨-, f1, f2, l1, l2⟩ := hy
  obtain ⟨-, v1⟩ := fmax_value fl fn
  obtain ⟨-, v2⟩ := fmin_value fh fo
  rw [abs_le] at hy1
  refine ⟨rfl, f1, f2, ?_, ?_⟩
  · rw [abs_le]
    constructor
    · rw [v1, vn]; exact le_max_right _ _
    · linarith
  · rw [abs_le]
    constructor
    · linarith
    · rw [v2, vo]; exact min_le_right _ _

/-- `cosI` of an interval at most `T ≤ 2^800` in magnitude that contains a point is accepted with
ends in `[-1, 1]`. -/
theorem cosI_bounded {a : Interval} {T : ℝ} (ha : Bounded a T) (hT : T ≤ 2 ^ 800) {x : ℝ}
    (hx : Contains a x) : Bounded (cosI Trig.invPi Trig.halfPi a) 1 := by
  have fm := (mid_bounded ha.2.1 ha.2.2.1 ha.2.2.2.1 ha.2.2.2.2 (hT.trans (by norm_num))).1
  have hw := Trig.TrigSinCos.cos_within (mid a) fm
  obtain ⟨s, fl, fh⟩ := lipschitz_accepts ha hT (Real.abs_cos_le_one _) hw
  obtain ⟨cs, cb⟩ := clamp_unit s fl fh
  have hc : (cosI Trig.invPi Trig.halfPi a).status = 0 := cs
  exact cb _ ((cosI_sound hc).2 x hx) (Real.abs_cos_le_one x)

/-- `sinI` of an interval at most `T ≤ 2^800` in magnitude that contains a point is accepted with
ends in `[-1, 1]`. -/
theorem sinI_bounded {a : Interval} {T : ℝ} (ha : Bounded a T) (hT : T ≤ 2 ^ 800) {x : ℝ}
    (hx : Contains a x) : Bounded (sinI Trig.invPi Trig.halfPi a) 1 := by
  have fm := (mid_bounded ha.2.1 ha.2.2.1 ha.2.2.2.1 ha.2.2.2.2 (hT.trans (by norm_num))).1
  have hw := Trig.TrigSinCos.sin_within (mid a) fm
  obtain ⟨s, fl, fh⟩ := lipschitz_accepts ha hT (Real.abs_sin_le_one _) hw
  obtain ⟨cs, cb⟩ := clamp_unit s fl fh
  have hc : (sinI Trig.invPi Trig.halfPi a).status = 0 := cs
  exact cb _ ((sinI_sound hc).2 x hx) (Real.abs_sin_le_one x)

/-! ### The frequency and the cells -/

theorem piI_bounded : Bounded piI 4 := by
  have hlo : (Float.ofBits 0x400921FB54442D18).toBits = 0x400921FB54442D18 :=
    toBits_ofBits_of_finite (by decide)
  have hhi : (Float.ofBits 0x400921FB54442D19).toBits = 0x400921FB54442D19 :=
    toBits_ofBits_of_finite (by decide)
  have slo : Wasm.IEEE64.scaledValue 0x400921FB54442D18 = 7074237752028440 * 2 ^ 1023 := by
    decide +kernel
  have shi : Wasm.IEEE64.scaledValue 0x400921FB54442D19 = 7074237752028441 * 2 ^ 1023 := by
    decide +kernel
  have vlo : value (0x400921FB54442D18 : UInt64) = 7074237752028440 / 2 ^ 51 := by
    simp only [value, slo]; push_cast; norm_num
  have vhi : value (0x400921FB54442D19 : UInt64) = 7074237752028441 / 2 ^ 51 := by
    simp only [value, shi]; push_cast; norm_num
  obtain ⟨-, f1, f2, -, -⟩ := encloses_pi rfl
  refine ⟨rfl, f1, f2, ?_, ?_⟩
  · show |value (Float.ofBits 0x400921FB54442D18).toBits| ≤ 4
    rw [hlo, vlo, abs_le]; constructor <;> norm_num
  · show |value (Float.ofBits 0x400921FB54442D19).toBits| ≤ 4
    rw [hhi, vhi, abs_le]; constructor <;> norm_num

/-- The interval of `ω = 2πk/L` is accepted and at most `2 · 2^57 / L` in magnitude for
`|k| ≤ 2^53` and `2^-400 ≤ L ≤ 2^400`. -/
theorem frequency_bounded {L : Float} {k : Int64} (hk : k.toInt.natAbs ≤ 2 ^ 53)
    (hL : Finite L.toBits) (hl : 1 / 2 ^ 400 ≤ value L.toBits) (hh : value L.toBits ≤ 2 ^ 400) :
    Bounded (frequency L k) (2 * (2 ^ 57 / value L.toBits)) := by
  have hp : 0 < value L.toBits := lt_of_lt_of_le (by positivity) hl
  have b2 : Bounded (point 2.0) 2 := by
    have := point_bounded two_value.1
    rwa [two_value.2, abs_two] at this
  have bk : Bounded (ofInt k) (2 ^ 53) := by
    obtain ⟨f, e⟩ := Signed64Value.toFloat_exact k hk
    have := point_bounded f
    rw [e] at this
    refine this.mono ?_
    rw [← Int.cast_abs, Int.abs_eq_natAbs]
    exact_mod_cast hk
  have hu : u = 1 / 2 ^ 53 := u_eq
  have hη : η = 1 / 2 ^ 1075 := η_eq
  have m1 := (mul_bounded b2 piI_bounded (by rw [hu, hη]; norm_num)).mono
    (B' := 9) (by rw [hu, hη]; norm_num)
  have m2 := (mul_bounded m1 bk (by rw [hu, hη]; norm_num)).mono
    (B' := 2 ^ 57) (by rw [hu, hη]; norm_num)
  have hq1 : 2 ^ 57 / value L.toBits ≤ 2 ^ 457 := by
    rw [div_le_iff₀ hp]
    have : (2 : ℝ) ^ 457 * (1 / 2 ^ 400) = 2 ^ 57 := by norm_num
    nlinarith
  have hq0 : 1 / 2 ^ 343 ≤ 2 ^ 57 / value L.toBits := by
    rw [le_div_iff₀ hp]
    have : (1 : ℝ) / 2 ^ 343 * 2 ^ 400 = 2 ^ 57 := by norm_num
    nlinarith
  have d := div_point_bounded m2 hL hp (by rw [hu, hη]; nlinarith)
  unfold frequency
  refine d.mono ?_
  rw [hu, hη]
  nlinarith

/-- A mesh of `[0, L]` has its points in `[0, L]`. -/
theorem node_mem {xs zlo zhi : Array Float} {L : Float} (hV : ValidMesh xs zlo zhi 0.0 L) {i : ℕ}
    (hi : i ≤ zlo.size) : 0 ≤ node xs i ∧ node xs i ≤ value L.toBits := by
  have hm : ∀ j < zlo.size, node xs j ≤ node xs (j + 1) := fun j hj =>
    hV.2.2.1.2.2.2.2.2.2 j (by rw [hV.1]; omega)
  have h0 : node xs 0 = 0 := by rw [hV.2.2.1.2.2.2.2.1, zero_lit_value.2]
  have hN : node xs zlo.size = value L.toBits := by
    rw [← hV.2.2.1.2.2.2.2.2.1, hV.1]; rfl
  exact ⟨h0 ▸ seq_mono hm (Nat.zero_le i) hi, hN ▸ seq_mono hm hi le_rfl⟩

/-- The interval of `ωs` on a cell `[x, y]` of `[0, L]` is accepted, at most `2^59` in magnitude,
and contains `ωx`. -/
theorem phase_bounded {L : Float} {k : Int64} (hk : k.toInt.natAbs ≤ 2 ^ 53)
    (hL : Finite L.toBits) (hl : 1 / 2 ^ 400 ≤ value L.toBits) (hh : value L.toBits ≤ 2 ^ 400)
    {x y : Float} (fx : Finite x.toBits) (fy : Finite y.toBits) (hx0 : 0 ≤ value x.toBits)
    (hxy : value x.toBits ≤ value y.toBits) (hyL : value y.toBits ≤ value L.toBits) :
    Bounded (mul (frequency L k) ⟨0, x, y⟩) (2 ^ 59) ∧
      Contains (mul (frequency L k) ⟨0, x, y⟩)
        (2 * Real.pi * (k.toInt : ℝ) / value L.toBits * value x.toBits) := by
  have hp : 0 < value L.toBits := lt_of_lt_of_le (by positivity) hl
  have bc : Bounded ⟨0, x, y⟩ (value L.toBits) := by
    refine ⟨rfl, fx, fy, ?_, ?_⟩
    · rw [abs_of_nonneg hx0]; linarith
    · rw [abs_of_nonneg (hx0.trans hxy)]; exact hyL
  have hu : u = 1 / 2 ^ 53 := u_eq
  have hη : η = 1 / 2 ^ 1075 := η_eq
  have e : 2 * (2 ^ 57 / value L.toBits) * value L.toBits = 2 ^ 58 := by
    field_simp
  have m := mul_bounded (frequency_bounded hk hL hl hh) bc (by rw [e, hu, hη]; norm_num)
  rw [e] at m
  have m' := m.mono (B' := 2 ^ 59) (by rw [hu, hη]; norm_num)
  refine ⟨m', encloses_mul (encloses_frequency hk) (fun _ => ⟨rfl, fx, fy, le_rfl, hxy⟩) m'.1⟩

/-- `cellCos` and `cellSin` on a cell `[x, y]` of `[0, L]` with an interval `[zl, zh]` at most
`2^400` in magnitude are accepted, at most `2^401` in magnitude, and contain a point. -/
theorem cell_bounded {L : Float} {k : Int64} (hk : k.toInt.natAbs ≤ 2 ^ 53)
    (hL : Finite L.toBits) (hl : 1 / 2 ^ 400 ≤ value L.toBits) (hh : value L.toBits ≤ 2 ^ 400)
    {x y zl zh : Float} (fx : Finite x.toBits) (fy : Finite y.toBits) (hx0 : 0 ≤ value x.toBits)
    (hxy : value x.toBits ≤ value y.toBits) (hyL : value y.toBits ≤ value L.toBits)
    (fzl : Finite zl.toBits) (fzh : Finite zh.toBits) (hz : value zl.toBits ≤ value zh.toBits)
    (bzl : |value zl.toBits| ≤ 2 ^ 400) (bzh : |value zh.toBits| ≤ 2 ^ 400) :
    (Bounded (cellCos Trig.invPi Trig.halfPi (frequency L k) zl zh x y) (2 ^ 401) ∧
      value (cellCos Trig.invPi Trig.halfPi (frequency L k) zl zh x y).lo.toBits ≤
        value (cellCos Trig.invPi Trig.halfPi (frequency L k) zl zh x y).hi.toBits) ∧
    (Bounded (cellSin Trig.invPi Trig.halfPi (frequency L k) zl zh x y) (2 ^ 401) ∧
      value (cellSin Trig.invPi Trig.halfPi (frequency L k) zl zh x y).lo.toBits ≤
        value (cellSin Trig.invPi Trig.halfPi (frequency L k) zl zh x y).hi.toBits) := by
  obtain ⟨bt, ct⟩ := phase_bounded hk hL hl hh fx fy hx0 hxy hyL
  have bz : Bounded ⟨0, zl, zh⟩ (2 ^ 400) := ⟨rfl, fzl, fzh, bzl, bzh⟩
  have cz : Contains ⟨0, zl, zh⟩ (value zl.toBits) := ⟨rfl, fzl, fzh, le_rfl, hz⟩
  have hu : u = 1 / 2 ^ 53 := u_eq
  have hη : η = 1 / 2 ^ 1075 := η_eq
  have bcos := cosI_bounded bt (by norm_num) ct
  have bsin := sinI_bounded bt (by norm_num) ct
  have mc := (mul_bounded bz bcos (by rw [hu, hη]; norm_num)).mono (B' := 2 ^ 401)
    (by rw [hu, hη]; norm_num)
  have ms := (mul_bounded bz bsin (by rw [hu, hη]; norm_num)).mono (B' := 2 ^ 401)
    (by rw [hu, hη]; norm_num)
  obtain ⟨-, -, -, l1, l2⟩ := (mul_sound mc.1).2.2 _ _ cz ((cosI_sound bcos.1).2 _ ct)
  obtain ⟨-, -, -, l3, l4⟩ := (mul_sound ms.1).2.2 _ _ cz ((sinI_sound bsin.1).2 _ ct)
  exact ⟨⟨mc, l1.trans l2⟩, ⟨ms, l3.trans l4⟩⟩

/-! ### The means and the modes -/

/-- An accepted `integratePanels` on a mesh of `[0, L]` with cells' intervals at most `B` in
magnitude has `|panelLow|` and `|panelHigh|` at most `panelMag`. -/
theorem panel_abs_le {xs flo fhi : Array Float} {a b : Float} (hV : ValidMesh xs flo fhi a b) :
    |panelLow xs flo| ≤ panelMag xs flo fhi ∧ |panelHigh xs flo fhi| ≤ panelMag xs flo fhi := by
  constructor
  · refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i hi => ?_)
    rw [abs_mul, abs_of_nonneg (width_nonneg hV (Finset.mem_range.mp hi))]
    exact mul_le_mul_of_nonneg_left (le_max_left _ _) (width_nonneg hV (Finset.mem_range.mp hi))
  · refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i hi => ?_)
    rw [abs_mul, abs_of_nonneg (width_nonneg hV (Finset.mem_range.mp hi))]
    exact mul_le_mul_of_nonneg_left (le_max_right _ _) (width_nonneg hV (Finset.mem_range.mp hi))

/-- `mean` on a mesh of `[0, L]` of fewer than `2^29` cells, `2^-400 ≤ L ≤ 2^400`, whose cells'
intervals are accepted, ordered, and at most `2^401` in magnitude, is accepted. -/
theorem mean_accepts {xs : Array Float} {cells : Array Interval} {n : UInt64} {L : Float}
    (h1 : xs.size < 2 ^ 64) (hn : n.toNat < 2 ^ 29) (hN : ValidNodes xs 0.0 L)
    (hsz : xs.size = n.toNat + 1) (hl : 1 / 2 ^ 400 ≤ value L.toBits)
    (hh : value L.toBits ≤ 2 ^ 400)
    (hc : ∀ i < n.toNat, Bounded cells[i]! (2 ^ 401) ∧
      value cells[i]!.lo.toBits ≤ value cells[i]!.hi.toBits) :
    (mean xs cells n L).status = 0 := by
  have hp : 0 < value L.toBits := lt_of_lt_of_le (by positivity) hl
  have hL : Finite L.toBits := hN.2.2.1
  unfold mean
  generalize hplo : (LeanExe.build n fun i => cells[i.toNat]!.lo) = plo
  generalize hphi : (LeanExe.build n fun i => cells[i.toNat]!.hi) = phi
  have hs1 : plo.size = n.toNat := by rw [← hplo]; exact LeanExe.Dialect.build_size _ _
  have hs2 : phi.size = n.toNat := by rw [← hphi]; exact LeanExe.Dialect.build_size _ _
  have hget : ∀ i < n.toNat, plo[i]! = cells[i]!.lo ∧ phi[i]! = cells[i]!.hi := fun i hi => by
    rw [← hplo, ← hphi, LeanExe.Dialect.build_get hi, LeanExe.Dialect.build_get hi,
      ofNat_toNat (by omega)]
    exact ⟨rfl, rfl⟩
  have hV : ValidMesh xs plo phi 0.0 L := by
    refine ⟨by rw [hs1]; exact hsz, by rw [hs1, hs2], hN, fun i hi => ?_⟩
    rw [hs1] at hi
    obtain ⟨e1, e2⟩ := hget i hi
    obtain ⟨⟨-, f1, f2, -, -⟩, hle⟩ := hc i hi
    rw [e1, e2]
    exact ⟨f1, f2, hle⟩
  have hw : ∑ i ∈ Finset.range plo.size, width xs i = value L.toBits := by
    rw [hs1]
    simp only [width]
    rw [Finset.sum_range_sub (fun i => node xs i)]
    have h0 : node xs 0 = 0 := by rw [hN.2.2.2.2.1, zero_lit_value.2]
    have hNn : node xs n.toNat = value L.toBits := by
      rw [← hN.2.2.2.2.2.1, hsz]; rfl
    rw [h0, hNn, sub_zero]
  have hmax : ∀ i ∈ Finset.range plo.size,
      max |value plo[i]!.toBits| |value phi[i]!.toBits| ≤ 2 ^ 401 := fun i hi => by
    rw [Finset.mem_range, hs1] at hi
    obtain ⟨e1, e2⟩ := hget i hi
    obtain ⟨⟨-, -, -, b1, b2⟩, -⟩ := hc i hi
    rw [e1, e2]
    exact max_le b1 b2
  have hS : panelMag xs plo phi ≤ 2 ^ 401 * value L.toBits := by
    unfold panelMag
    calc ∑ i ∈ Finset.range plo.size, width xs i * max |value plo[i]!.toBits| |value phi[i]!.toBits|
        ≤ ∑ i ∈ Finset.range plo.size, width xs i * 2 ^ 401 :=
          Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (hmax i hi)
            (width_nonneg hV (Finset.mem_range.mp hi))
      _ = 2 ^ 401 * value L.toBits := by rw [← Finset.sum_mul, hw, mul_comm]
  have hZ : valueMag plo phi ≤ (n.toNat : ℝ) * 2 ^ 401 := by
    unfold valueMag
    calc ∑ i ∈ Finset.range plo.size, max |value plo[i]!.toBits| |value phi[i]!.toBits|
        ≤ ∑ _i ∈ Finset.range plo.size, (2 : ℝ) ^ 401 := Finset.sum_le_sum hmax
      _ = (n.toNat : ℝ) * 2 ^ 401 := by rw [Finset.sum_const, Finset.card_range, hs1, nsmul_eq_mul]
  have hnR : (n.toNat : ℝ) < 2 ^ 29 := by exact_mod_cast hn
  have hS0 : 0 ≤ panelMag xs plo phi := panelMag_nonneg hV
  have hZ0 : 0 ≤ valueMag plo phi := valueMag_nonneg plo phi
  have hacc := integratePanels_accepts h1 (by rw [hs1]; exact hn) (by rw [hs2]; omega) hV
    (by rw [zero_lit_value.2]; linarith) (by nlinarith)
  have h2' : plo.size < 2 ^ 64 := by rw [hs1]; omega
  have h3' : phi.size < 2 ^ 64 := by rw [hs2]; omega
  obtain ⟨fl, fh, -, -, -⟩ := integratePanels_ends h1 h2' h3' hacc
  obtain ⟨nl, nh⟩ := integratePanels_near h1 (by rw [hs1]; exact hn) h3' hacc
  obtain ⟨pl, ph⟩ := panel_abs_le hV
  rw [hs1] at nl nh
  set D := ((n.toNat : ℝ) + 2) * (panelMag xs plo phi / 2 ^ 48 + 1 / 2 ^ 1071) +
    valueMag plo phi / 2 ^ 1073 with hD
  have hDb : panelMag xs plo phi + D ≤ 2 ^ 402 * value L.toBits + 1 / 2 ^ 600 := by
    rw [hD]
    nlinarith
  have bI : Bounded (integratePanels xs plo phi 0.0 L) (2 ^ 402 * value L.toBits + 1 / 2 ^ 600) := by
    refine ⟨hacc, fl, fh, ?_, ?_⟩
    · have := abs_sub_abs_le_abs_sub (value (integratePanels xs plo phi 0.0 L).lo.toBits)
        (panelLow xs plo)
      linarith
    · have := abs_sub_abs_le_abs_sub (value (integratePanels xs plo phi 0.0 L).hi.toBits)
        (panelHigh xs plo phi)
      linarith
  have hB : (2 ^ 402 * value L.toBits + 1 / 2 ^ 600) / value L.toBits ≤ 2 ^ 403 := by
    rw [div_le_iff₀ hp]
    nlinarith
  have hu : u = 1 / 2 ^ 53 := u_eq
  have hη : η = 1 / 2 ^ 1075 := η_eq
  exact (div_point_bounded bI hL hp (by rw [hu, hη]; nlinarith)).1

/-- **Acceptance of one mode.**  On a mesh of `[0, L]` of fewer than `2^29` cells with
`2^-400 ≤ L ≤ 2^400`, `|k| ≤ 2^53`, and cells' intervals at most `2^400` in magnitude, `modeCoeff`
is accepted. -/
theorem modeCoeff_accepts {xs zlo zhi : Array Float} {L : Float} {k : Int64}
    (h1 : xs.size < 2 ^ 64) (hn : zlo.size < 2 ^ 29) (hV : ValidMesh xs zlo zhi 0.0 L)
    (hk : k.toInt.natAbs ≤ 2 ^ 53) (hl : 1 / 2 ^ 400 ≤ value L.toBits)
    (hh : value L.toBits ≤ 2 ^ 400)
    (hz : ∀ i < zlo.size, |value zlo[i]!.toBits| ≤ 2 ^ 400 ∧ |value zhi[i]!.toBits| ≤ 2 ^ 400) :
    (modeCoeff Trig.invPi Trig.halfPi xs zlo zhi L k).1.status = 0 := by
  have h2 : zlo.size < 2 ^ 64 := hn.trans (by norm_num)
  have hnn : zlo.size.toUInt64.toNat = zlo.size := toNat_toUInt64 h2
  have hL : Finite L.toBits := hV.2.2.1.2.2.1
  have cells : ∀ i < zlo.size,
      (Bounded (cellCos Trig.invPi Trig.halfPi (frequency L k) zlo[i]! zhi[i]! xs[i]! xs[i + 1]!)
          (2 ^ 401) ∧
        value (cellCos Trig.invPi Trig.halfPi (frequency L k) zlo[i]! zhi[i]! xs[i]!
          xs[i + 1]!).lo.toBits ≤
        value (cellCos Trig.invPi Trig.halfPi (frequency L k) zlo[i]! zhi[i]! xs[i]!
          xs[i + 1]!).hi.toBits) ∧
      (Bounded (cellSin Trig.invPi Trig.halfPi (frequency L k) zlo[i]! zhi[i]! xs[i]! xs[i + 1]!)
          (2 ^ 401) ∧
        value (cellSin Trig.invPi Trig.halfPi (frequency L k) zlo[i]! zhi[i]! xs[i]!
          xs[i + 1]!).lo.toBits ≤
        value (cellSin Trig.invPi Trig.halfPi (frequency L k) zlo[i]! zhi[i]! xs[i]!
          xs[i + 1]!).hi.toBits) := fun i hi => by
    obtain ⟨n0, -⟩ := node_mem hV (i := i) hi.le
    obtain ⟨-, nL⟩ := node_mem hV (i := i + 1) hi
    have hxs := hV.2.2.1.2.2.2.1
    have hsz := hV.1
    obtain ⟨fz1, fz2, hzle⟩ := hV.2.2.2 i hi
    exact cell_bounded hk hL hl hh (hxs i (by omega)) (hxs (i + 1) (by omega)) n0
      (hV.2.2.1.2.2.2.2.2.2 i (by omega)) nL fz1 fz2 hzle (hz i hi).1 (hz i hi).2
  have hget : ∀ i < zlo.size,
      (cosCells Trig.invPi Trig.halfPi xs zlo zhi L k)[i]! =
          cellCos Trig.invPi Trig.halfPi (frequency L k) zlo[i]! zhi[i]! xs[i]! xs[i + 1]! ∧
        (sinCells Trig.invPi Trig.halfPi xs zlo zhi L k)[i]! =
          cellSin Trig.invPi Trig.halfPi (frequency L k) zlo[i]! zhi[i]! xs[i]! xs[i + 1]! :=
    fun i hi => by
      have hi' : i < zlo.size.toUInt64.toNat := by rw [hnn]; exact hi
      simp only [cosCells, sinCells]
      rw [LeanExe.Dialect.build_get hi', LeanExe.Dialect.build_get hi', ofNat_toNat (by omega),
        ofNat_succ_toNat (by omega)]
      exact ⟨rfl, rfl⟩
  have hmc : (mean xs (cosCells Trig.invPi Trig.halfPi xs zlo zhi L k) zlo.size.toUInt64 L).status
      = 0 :=
    mean_accepts h1 (by rw [hnn]; exact hn) hV.2.2.1 (by rw [hnn]; exact hV.1) hl hh
      fun i hi => by rw [hnn] at hi; rw [(hget i hi).1]; exact (cells i hi).1
  have hms : (mean xs (sinCells Trig.invPi Trig.halfPi xs zlo zhi L k) zlo.size.toUInt64 L).status
      = 0 :=
    mean_accepts h1 (by rw [hnn]; exact hn) hV.2.2.1 (by rw [hnn]; exact hV.1) hl hh
      fun i hi => by rw [hnn] at hi; rw [(hget i hi).2]; exact (cells i hi).2
  have hac : allAccepted (cosCells Trig.invPi Trig.halfPi xs zlo zhi L k) zlo.size.toUInt64 = true :=
    allAccepted_iff.mpr fun i hi => by
      rw [hnn] at hi; rw [(hget i hi).1]; exact (cells i hi).1.1.1
  have has : allAccepted (sinCells Trig.invPi Trig.halfPi xs zlo zhi L k) zlo.size.toUInt64 = true :=
    allAccepted_iff.mpr fun i hi => by
      rw [hnn] at hi; rw [(hget i hi).2]; exact (cells i hi).2.1.1
  have hneg : (neg (mean xs (sinCells Trig.invPi Trig.halfPi xs zlo zhi L k)
      zlo.size.toUInt64 L)).status = 0 := by
    unfold neg; simp [hms]
  rw [modeCoeff_eq, ite_eq_left (by simp only [hac, has, hmc, hneg, Bool.and_self, beq_self_eq_true])]
  exact hmc

/-- **Acceptance.**  `fourierCoeff` accepts valid input of fewer than `2^29` cells with
`|k| ≤ 2^53`, `2^-400 ≤ L ≤ 2^400`, and cells' intervals at most `2^400` in magnitude. -/
theorem fourierCoeff_accepts {xs zlo zhi : Array Float} {L : Float} {k : Int64}
    (h1 : xs.size < 2 ^ 64) (hn : zlo.size < 2 ^ 29) (h3 : zhi.size < 2 ^ 64)
    (hI : ValidInput xs zlo zhi L) (hk : k.toInt.natAbs ≤ 2 ^ 53)
    (hl : 1 / 2 ^ 400 ≤ value L.toBits) (hh : value L.toBits ≤ 2 ^ 400)
    (hz : ∀ i < zlo.size, |value zlo[i]!.toBits| ≤ 2 ^ 400 ∧ |value zhi[i]!.toBits| ≤ 2 ^ 400) :
    (fourierCoeff xs zlo zhi L k).1.status = 0 := by
  rw [fourierCoeff_eq, ite_eq_left (by
    rw [Bool.and_eq_true, validInput_iff h1 (hn.trans (by norm_num)) h3, modeOk_iff]
    exact ⟨hI, hk⟩)]
  exact modeCoeff_accepts h1 hn hI.2 hk hl hh hz

/-- **Acceptance of the modes.**  `fourierCoeffs` accepts valid input of fewer than `2^29` cells
with `K ≤ 2^53`, `2^-400 ≤ L ≤ 2^400`, and cells' intervals at most `2^400` in magnitude. -/
theorem fourierCoeffs_accepts {xs zlo zhi : Array Float} {L : Float} {K : UInt64}
    (h1 : xs.size < 2 ^ 64) (hn : zlo.size < 2 ^ 29) (h3 : zhi.size < 2 ^ 64)
    (hI : ValidInput xs zlo zhi L) (hK : K.toNat ≤ 2 ^ 53)
    (hl : 1 / 2 ^ 400 ≤ value L.toBits) (hh : value L.toBits ≤ 2 ^ 400)
    (hz : ∀ i < zlo.size, |value zlo[i]!.toBits| ≤ 2 ^ 400 ∧ |value zhi[i]!.toBits| ≤ 2 ^ 400) :
    (fourierCoeffs xs zlo zhi L K).status = 0 := by
  have hm : modesOk Trig.invPi Trig.halfPi xs zlo zhi L K = true := by
    refine LeanExe.Dialect.loop_and_iff.mpr fun j hj => ?_
    rw [count_toNat hK] at hj
    have hjn : (UInt64.ofNat j).toNat = j := ofNat_toNat (by omega)
    have hj' : j < (2 * K + 1).toNat := by rw [count_toNat hK]; exact hj
    rw [hjn, LeanExe.Dialect.build_get hj']
    obtain ⟨e, hk⟩ := mode_toInt hK hj
    have a := modeCoeff_accepts h1 hn hI.2 (by rw [e]; exact hk) hl hh hz
      (k := (UInt64.ofNat j).toInt64 - K.toInt64)
    have b := (modeCoeff_status Trig.invPi Trig.halfPi xs zlo zhi L
      ((UInt64.ofNat j).toInt64 - K.toInt64)).1
    rw [a] at b
    simp only [a, b, beq_self_eq_true, Bool.and_self]
  rw [fourierCoeffs_eq, ite_eq_left (by
    rw [Bool.and_eq_true, validInput_iff h1 (hn.trans (by norm_num)) h3, decide_eq_true_iff,
      count_le_iff]
    exact ⟨hI, hK⟩), ite_eq_left hm]

end Library.Numerics.Integration.Fourier
