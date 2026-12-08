module

public import Library.Numerics.Integration.Simpson.Program
public import Library.Numerics.Integration.Simpson.Spec
public import Library.Numerics.Integration.Midpoint
public import LeanExe.ProofKit.PolyBound

@[expose] public section

/-!
Soundness of Simpson's rule on a mesh.  `validSimpson_iff` equates the program's check with
`ValidSimpson`.  The binary64 neighbors of `1/6` enclose it (`sixth_contains`), so an accepted
`cellValue` contains `(u + 4 v + w)/6` for `u`, `v`, and `w` in its operands
(`cellValue_contains`).  An accepted `cellError` is at least `d (y - x)⁵ / 2880` and an accepted
`errorSum` at least the sum of these bounds, each operation rounding up (`cellError_lower`,
`errorSum_lower`), and on valid input that sum is `ruleError` (`errorSum_ruleError`).
`integrateSimpson` is the quadrature contractions' `widen` of the panel integrator's
`integratePanels` on the cells' value intervals by `errorSum` (`integrateSimpson_eq`).  On an
accepted result, the panel integrator's `integratePanels_accepted` and `widths_valid` let the
quadrature contractions' `weightedSum_sound` apply to the widths `hᵢ` and the values
`(f(xᵢ) + 4 f(mᵢ) + f(xᵢ₊₁))/6`, whose dot product is the composite rule (`widthVec_dot`).
`integral_near_rule` places the rule within `ruleError` of the integral, and `widen_contains`
gives the inclusion (`integrateSimpson_sound`).  The panel integrator's `integratePanels_ends`
with `value_ends` and `widen_contains` gives the bracket of
`[ruleLow - ruleError, ruleHigh + ruleError]` (`integrateSimpson_ends`).
-/

namespace Library.Numerics.Integration.Simpson

open Library.Numerics.Bounds Library.Numerics.Interval Library.Numerics.LinearAlgebra.Interval
open Library.Numerics.LinearAlgebra.Interval.Contraction
open CodeLib.IEEE64 (value Finite)
open MeasureTheory

/-! ### Constants -/

theorem sixthLo_value : Finite (0.16666666666666666 : Float).toBits ∧
    value (0.16666666666666666 : Float).toBits ≤ 1 / 6 := by
  have hb : (0.16666666666666666 : Float).toBits = 0x3FC5555555555555 := by decide +kernel
  refine ⟨by rw [hb]; unfold CodeLib.IEEE64.Finite; decide +kernel, ?_⟩
  rw [hb, ← LeanExe.ProofKit.PolyBound.ratOfWord_cast]
  have : LeanExe.ProofKit.PolyBound.ratOfWord 0x3FC5555555555555 ≤ 1 / 6 := by decide +kernel
  calc _ ≤ ((1 / 6 : ℚ) : ℝ) := Rat.cast_le.mpr this
    _ = 1 / 6 := by norm_num

theorem sixthHi_value : Finite (0.16666666666666669 : Float).toBits ∧
    1 / 6 ≤ value (0.16666666666666669 : Float).toBits := by
  have hb : (0.16666666666666669 : Float).toBits = 0x3FC5555555555556 := by decide +kernel
  refine ⟨by rw [hb]; unfold CodeLib.IEEE64.Finite; decide +kernel, ?_⟩
  rw [hb, ← LeanExe.ProofKit.PolyBound.ratOfWord_cast]
  have : 1 / 6 ≤ LeanExe.ProofKit.PolyBound.ratOfWord 0x3FC5555555555556 := by decide +kernel
  calc (1 / 6 : ℝ) = ((1 / 6 : ℚ) : ℝ) := by norm_num
    _ ≤ _ := Rat.cast_le.mpr this

theorem four_value : Finite (4.0 : Float).toBits ∧ value (4.0 : Float).toBits = 4 := by
  have hb : (4.0 : Float).toBits = 0x4010000000000000 := by decide +kernel
  refine ⟨by rw [hb]; unfold CodeLib.IEEE64.Finite; decide +kernel, ?_⟩
  rw [hb, ← LeanExe.ProofKit.PolyBound.ratOfWord_cast]
  have : LeanExe.ProofKit.PolyBound.ratOfWord 0x4010000000000000 = 4 := by decide +kernel
  exact_mod_cast this

theorem errc_value : Finite (0.00034722222222222224 : Float).toBits ∧
    1 / 2880 ≤ value (0.00034722222222222224 : Float).toBits := by
  have hb : (0.00034722222222222224 : Float).toBits = 0x3F36C16C16C16C17 := by decide +kernel
  refine ⟨by rw [hb]; unfold CodeLib.IEEE64.Finite; decide +kernel, ?_⟩
  rw [hb, ← LeanExe.ProofKit.PolyBound.ratOfWord_cast]
  have : 1 / 2880 ≤ LeanExe.ProofKit.PolyBound.ratOfWord 0x3F36C16C16C16C17 := by decide +kernel
  calc (1 / 2880 : ℝ) = ((1 / 2880 : ℚ) : ℝ) := by norm_num
    _ ≤ _ := Rat.cast_le.mpr this

/-! ### The checks -/

theorem toNat_succ {n : ℕ} (h : n + 1 < 2 ^ 64) : (n.toUInt64 + 1).toNat = n + 1 := by
  rw [UInt64.toNat_add, toNat_toUInt64 (by omega)]
  simp
  omega

theorem size_of_succ {m n : ℕ} (hm : m < 2 ^ 64) (hn : n + 1 < 2 ^ 64)
    (e : (m.toUInt64 == n.toUInt64 + 1) = true) : m = n + 1 := by
  have := congrArg UInt64.toNat (beq_iff_eq.mp e)
  rwa [toNat_toUInt64 hm, toNat_succ hn] at this

theorem validSimpson_iff {xs vlo vhi mlo mhi d4 : Array Float} {a b : Float}
    (h1 : xs.size < 2 ^ 64) (h2 : vlo.size < 2 ^ 64) (h3 : vhi.size < 2 ^ 64)
    (h4 : mlo.size < 2 ^ 64) (h5 : mhi.size < 2 ^ 64) (h6 : d4.size < 2 ^ 64) :
    validSimpson xs vlo vhi mlo mhi d4 a b = true ↔ ValidSimpson xs vlo vhi mlo mhi d4 a b := by
  unfold validSimpson ValidSimpson
  simp only
  constructor
  · intro h
    split_ifs at h with hs
    · simp only [Bool.and_eq_true] at hs h
      obtain ⟨⟨e1, e2⟩, e3⟩ := hs
      obtain ⟨⟨hm, hv⟩, hd⟩ := h
      have hM := (validMesh_iff h1 h4 h5).mp hm
      have hx : xs.size = mlo.size + 1 := hM.1
      have s1 := size_of_succ h2 (by omega) e1
      have s2 := size_of_succ h3 (by omega) e2
      have s3 : d4.size = mlo.size := size_eq_of_toUInt64 h6 h4 (beq_iff_eq.mp e3)
      rw [LeanExe.Dialect.loop_and_iff, toNat_succ (by omega)] at hv
      rw [LeanExe.Dialect.loop_and_iff, toNat_toUInt64 h4] at hd
      refine ⟨hM, by omega, by omega, s3, fun i hi => ?_, fun i hi => ?_⟩
      · have := hv i (by omega)
        rw [ofNat_toNat (by omega)] at this
        simp only [Bool.and_eq_true] at this
        obtain ⟨⟨f1, f2⟩, l⟩ := this
        rw [finite_iff] at f1 f2
        exact ⟨f1, f2, (Library.Numerics.Integration.float_le_of f1 f2).mp l⟩
      · have := hd i hi
        rw [ofNat_toNat (by omega)] at this
        simp only [Bool.and_eq_true] at this
        obtain ⟨f1, l⟩ := this
        rw [finite_iff] at f1
        refine ⟨f1, ?_⟩
        have := (Library.Numerics.Integration.float_le_of zero_lit_value.1 f1).mp l
        rwa [zero_lit_value.2] at this
  · rintro ⟨hM, s1, s2, s3, hv, hd⟩
    have hx : xs.size = mlo.size + 1 := hM.1
    have c : (vlo.size.toUInt64 == mlo.size.toUInt64 + 1 && vhi.size.toUInt64 ==
        mlo.size.toUInt64 + 1 && d4.size.toUInt64 == mlo.size.toUInt64) = true := by
      simp only [Bool.and_eq_true, beq_iff_eq]
      refine ⟨⟨?_, ?_⟩, by rw [s3]⟩
      · rw [s1, hx]; apply UInt64.toNat_inj.mp
        rw [toNat_toUInt64 (by omega), toNat_succ (by omega)]
      · rw [s2, hx]; apply UInt64.toNat_inj.mp
        rw [toNat_toUInt64 (by omega), toNat_succ (by omega)]
    rw [ite_eq_left c]
    simp only [Bool.and_eq_true]
    refine ⟨⟨(validMesh_iff h1 h4 h5).mpr hM, ?_⟩, ?_⟩
    · rw [LeanExe.Dialect.loop_and_iff, toNat_succ (by omega)]
      intro k hk
      rw [ofNat_toNat (by omega)]
      obtain ⟨f1, f2, l⟩ := hv k (by omega)
      simp only [Bool.and_eq_true]
      exact ⟨⟨(finite_iff _).mpr f1, (finite_iff _).mpr f2⟩,
        (Library.Numerics.Integration.float_le_of f1 f2).mpr l⟩
    · rw [LeanExe.Dialect.loop_and_iff, toNat_toUInt64 h4]
      intro k hk
      rw [ofNat_toNat (by omega)]
      obtain ⟨f1, l⟩ := hd k hk
      simp only [Bool.and_eq_true]
      refine ⟨(finite_iff _).mpr f1, ?_⟩
      apply (Library.Numerics.Integration.float_le_of zero_lit_value.1 f1).mpr
      rwa [zero_lit_value.2]

/-! ### The values -/

/-- The point interval of a finite word contains its value. -/
theorem point_contains {x : Float} (hx : Finite x.toBits) : Contains ⟨0, x, x⟩ (value x.toBits) :=
  ⟨rfl, hx, hx, le_rfl, le_rfl⟩

theorem sixth_contains : Contains ⟨0, 0.16666666666666666, 0.16666666666666669⟩ (1 / 6) :=
  ⟨rfl, sixthLo_value.1, sixthHi_value.1, sixthLo_value.2, sixthHi_value.2⟩

theorem four_contains : Contains ⟨0, 4.0, 4.0⟩ 4 := by
  have := point_contains four_value.1
  rwa [four_value.2] at this

/-- An accepted `cellValue` contains `(u + 4 v + w)/6` for `u`, `v`, `w` in its operands. -/
theorem cellValue_contains {ul uh vl vh wl wh : Float} {u v w : ℝ}
    (h : (cellValue ul uh vl vh wl wh).status = 0) (hu : Contains ⟨0, ul, uh⟩ u)
    (hv : Contains ⟨0, vl, vh⟩ v) (hw : Contains ⟨0, wl, wh⟩ w) :
    Contains (cellValue ul uh vl vh wl wh) ((u + 4 * v + w) / 6) := by
  unfold cellValue at h ⊢
  obtain ⟨s0, -, h6⟩ := mul_sound h
  obtain ⟨s1, -, ha⟩ := add_sound s0
  obtain ⟨-, s3, hb⟩ := add_sound s1
  obtain ⟨-, -, hm⟩ := mul_sound s3
  have := h6 _ _ (ha _ _ (hb _ _ hu (hm _ _ four_contains hv)) hw) sixth_contains
  rwa [mul_one_div] at this

theorem valuesOk_iff {vlo vhi mlo mhi : Array Float} {n : UInt64} :
    valuesOk vlo vhi mlo mhi n = true ↔
      ∀ k < n.toNat, (cellValue vlo[k]! vhi[k]! mlo[k]! mhi[k]! vlo[k + 1]! vhi[k + 1]!).status =
        0 := by
  unfold valuesOk
  rw [LeanExe.Dialect.loop_and_iff]
  refine forall_congr' fun k => imp_congr_right fun hk => ?_
  have hn : n.toNat < 2 ^ 64 := n.toNat_lt
  rw [ofNat_toNat (by omega), Library.Numerics.Integration.ofNat_succ_toNat (by omega),
    beq_iff_eq]

/-! ### The remainder -/

/-- The steps of `cellError` as opaque values. -/
theorem cellError_steps (x y d : Float) :
    ∃ h h2 h4 h5 p q : Checked, h = outSub true y x ∧ h2 = outMul true h.value h.value ∧
      h4 = outMul true h2.value h2.value ∧ h5 = outMul true h4.value h.value ∧
      p = outMul true d h5.value ∧ q = outMul true p.value 0.00034722222222222224 ∧
      cellError x y d = if h.status == 0 && h2.status == 0 && h4.status == 0 &&
          h5.status == 0 && p.status == 0 && q.status == 0 then q
        else ⟨1, 0.0⟩ :=
  ⟨_, _, _, _, _, _, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- An accepted bound of a cell's remainder is finite and at least `d (y - x)⁵ / 2880` for
`x ≤ y` and `d ≥ 0`. -/
theorem cellError_lower {x y d : Float} (h : (cellError x y d).status = 0)
    (hxy : value x.toBits ≤ value y.toBits) (hd : 0 ≤ value d.toBits) :
    Finite (cellError x y d).value.toBits ∧
      value d.toBits * (value y.toBits - value x.toBits) ^ 5 / 2880 ≤
        value (cellError x y d).value.toBits := by
  obtain ⟨g, g2, g4, g5, p, q, e1, e2, e3, e4, e5, e6, ec⟩ := cellError_steps x y d
  rw [ec] at h ⊢
  split_ifs at h ⊢ with hc
  · simp only [Bool.and_eq_true, beq_iff_eq] at hc
    obtain ⟨⟨⟨⟨⟨c1, c2⟩, c3⟩, c4⟩, c5⟩, c6⟩ := hc
    subst e1 e2 e3 e4 e5 e6
    have l1 := (Library.Numerics.Integration.outSub_up c1).2
    have l2 := (Library.Numerics.Integration.outMul_up c2).2
    have l3 := (Library.Numerics.Integration.outMul_up c3).2
    have l4 := (Library.Numerics.Integration.outMul_up c4).2
    have l5 := (Library.Numerics.Integration.outMul_up c5).2
    obtain ⟨f6, l6⟩ := Library.Numerics.Integration.outMul_up c6
    refine ⟨f6, ?_⟩
    set w := value y.toBits - value x.toBits
    set v1 := value (outSub true y x).value.toBits
    set v2 := value (outMul true (outSub true y x).value (outSub true y x).value).value.toBits
    set v4 := value (outMul true (outMul true (outSub true y x).value
      (outSub true y x).value).value (outMul true (outSub true y x).value
      (outSub true y x).value).value).value.toBits
    have a0 : 0 ≤ w := by simp only [w]; linarith
    have q2 : w ^ 2 ≤ v2 := by nlinarith
    have q4 : w ^ 4 ≤ v4 := by nlinarith [pow_nonneg a0 2]
    have q5 : w ^ 5 ≤ value (outMul true (outMul true (outMul true (outSub true y x).value
        (outSub true y x).value).value (outMul true (outSub true y x).value
        (outSub true y x).value).value).value (outSub true y x).value).value.toBits := by
      have := mul_le_mul q4 l1 a0 ((pow_nonneg a0 4).trans q4)
      nlinarith
    have q6 := mul_le_mul_of_nonneg_left q5 hd
    have hc := errc_value.2
    have hp : 0 ≤ value d.toBits * w ^ 5 := mul_nonneg hd (pow_nonneg a0 5)
    nlinarith
  · simp at h

theorem errorSum_eq (xs d4 : Array Float) (n : UInt64) :
    errorSum xs d4 n = LeanExe.loop n (⟨0, 0.0⟩ : Checked) fun i s =>
      if s.status == 0 && (cellError xs[i.toNat]! xs[(i + 1).toNat]! d4[i.toNat]!).status == 0
      then outAdd true s.value (cellError xs[i.toNat]! xs[(i + 1).toNat]! d4[i.toNat]!).value
      else ⟨1, 0.0⟩ := rfl

/-- The remainder bound of the first `k` cells. -/
noncomputable def errorPart (xs d4 : Array Float) (k : ℕ) : ℝ :=
  ∑ i ∈ Finset.range k, value d4[i]!.toBits * width xs i ^ 5 / 2880

/-- An accepted bound of the remainders is finite and at least the exact bound, for cells with
ordered points and bounds that are not negative. -/
theorem errorSum_lower {xs d4 : Array Float} {n : UInt64}
    (hc : ∀ i < n.toNat, node xs i ≤ node xs (i + 1) ∧ 0 ≤ value d4[i]!.toBits)
    (h : (errorSum xs d4 n).status = 0) :
    Finite (errorSum xs d4 n).value.toBits ∧
      errorPart xs d4 n.toNat ≤ value (errorSum xs d4 n).value.toBits := by
  have hn : n.toNat < 2 ^ 64 := n.toNat_lt
  rw [errorSum_eq] at h ⊢
  have key := LeanExe.Dialect.loop_induction (n := n) (init := (⟨0, 0.0⟩ : Checked))
    (f := fun i s =>
      if s.status == 0 && (cellError xs[i.toNat]! xs[(i + 1).toNat]! d4[i.toNat]!).status == 0
      then outAdd true s.value (cellError xs[i.toNat]! xs[(i + 1).toNat]! d4[i.toNat]!).value
      else ⟨1, 0.0⟩)
    (fun k s => s.status = 0 → Finite s.value.toBits ∧ errorPart xs d4 k ≤ value s.value.toBits)
    (fun _ => ⟨zero_lit_value.1, by simp [errorPart, zero_lit_value.2]⟩)
    (fun k s hk ih hs => by
      rw [ofNat_toNat (by omega), Library.Numerics.Integration.ofNat_succ_toNat (by omega)] at hs ⊢
      split_ifs at hs ⊢ with hcd
      · simp only [Bool.and_eq_true, beq_iff_eq] at hcd
        obtain ⟨f0, l0⟩ := ih hcd.1
        obtain ⟨l1, l2⟩ := hc k hk
        obtain ⟨-, lq⟩ := cellError_lower hcd.2 l1 l2
        obtain ⟨fn, ln⟩ := Library.Numerics.Integration.outAdd_up hs
        refine ⟨fn, ?_⟩
        rw [errorPart, Finset.sum_range_succ]
        exact le_trans (add_le_add l0 lq) ln
      · simp at hs)
  exact key h

/-! ### The result -/

/-- The arrays of the ends of the values' intervals of the first `n` cells. -/
abbrev vLo (vlo vhi mlo mhi : Array Float) (n : UInt64) : Array Float :=
  LeanExe.build n fun i => (cellValue vlo[i.toNat]! vhi[i.toNat]! mlo[i.toNat]! mhi[i.toNat]!
    vlo[(i + 1).toNat]! vhi[(i + 1).toNat]!).lo

abbrev vHi (vlo vhi mlo mhi : Array Float) (n : UInt64) : Array Float :=
  LeanExe.build n fun i => (cellValue vlo[i.toNat]! vhi[i.toNat]! mlo[i.toNat]! mhi[i.toNat]!
    vlo[(i + 1).toNat]! vhi[(i + 1).toNat]!).hi

/-- The interval of the composite rule's sum before the widening. -/
abbrev panels (xs vlo vhi mlo mhi : Array Float) (a b : Float) : Interval :=
  Library.Numerics.Integration.integratePanels xs (vLo vlo vhi mlo mhi mlo.size.toUInt64)
    (vHi vlo vhi mlo mhi mlo.size.toUInt64) a b

theorem integrateSimpson_eq (xs vlo vhi mlo mhi d4 : Array Float) (a b : Float) :
    integrateSimpson xs vlo vhi mlo mhi d4 a b =
      if validSimpson xs vlo vhi mlo mhi d4 a b then
        if valuesOk vlo vhi mlo mhi mlo.size.toUInt64 &&
            (errorSum xs d4 mlo.size.toUInt64).status == 0 then
          widen (panels xs vlo vhi mlo mhi a b) (errorSum xs d4 mlo.size.toUInt64).value
        else ⟨1, 0.0, 0.0⟩
      else ⟨3, 0.0, 0.0⟩ := rfl

theorem build_get' {g : UInt64 → Float} {n : UInt64} {j : ℕ} (hj : j < n.toNat) :
    (LeanExe.build n g)[j]! = g (UInt64.ofNat j) :=
  LeanExe.Dialect.build_get hj

/-- The sizes and the elements of the values' arrays. -/
theorem values_of (vlo vhi mlo mhi : Array Float) (h4 : mlo.size < 2 ^ 64) :
    (vLo vlo vhi mlo mhi mlo.size.toUInt64).size = mlo.size ∧
      (vHi vlo vhi mlo mhi mlo.size.toUInt64).size = mlo.size ∧
      ∀ j < mlo.size,
        (vLo vlo vhi mlo mhi mlo.size.toUInt64)[j]! =
          (cellValue vlo[j]! vhi[j]! mlo[j]! mhi[j]! vlo[j + 1]! vhi[j + 1]!).lo ∧
        (vHi vlo vhi mlo mhi mlo.size.toUInt64)[j]! =
          (cellValue vlo[j]! vhi[j]! mlo[j]! mhi[j]! vlo[j + 1]! vhi[j + 1]!).hi := by
  have hn : mlo.size.toUInt64.toNat = mlo.size := toNat_toUInt64 h4
  refine ⟨by rw [vLo, LeanExe.Dialect.build_size, hn], by rw [vHi, LeanExe.Dialect.build_size, hn],
    fun j hj => ?_⟩
  have hj' : j < mlo.size.toUInt64.toNat := by rw [hn]; exact hj
  have e1 : (UInt64.ofNat j).toNat = j := ofNat_toNat (by omega)
  have e2 : (UInt64.ofNat j + 1).toNat = j + 1 :=
    Library.Numerics.Integration.ofNat_succ_toNat (by omega)
  refine ⟨?_, ?_⟩ <;> rw [build_get' hj'] <;> simp only [e1, e2]

/-- On valid input with accepted values, the value interval of cell `j` contains
`(u + 4 v + w)/6` for `u`, `v`, `w` in the input intervals of the cell. -/
theorem value_contains {xs vlo vhi mlo mhi d4 : Array Float} {a b : Float}
    (hV : ValidSimpson xs vlo vhi mlo mhi d4 a b) {j : ℕ} (hj : j < mlo.size)
    (hc : (cellValue vlo[j]! vhi[j]! mlo[j]! mhi[j]! vlo[j + 1]! vhi[j + 1]!).status = 0)
    {u v w : ℝ} (hu : value vlo[j]!.toBits ≤ u ∧ u ≤ value vhi[j]!.toBits)
    (hv : value mlo[j]!.toBits ≤ v ∧ v ≤ value mhi[j]!.toBits)
    (hw : value vlo[j + 1]!.toBits ≤ w ∧ w ≤ value vhi[j + 1]!.toBits) :
    Contains (cellValue vlo[j]! vhi[j]! mlo[j]! mhi[j]! vlo[j + 1]! vhi[j + 1]!)
      ((u + 4 * v + w) / 6) := by
  have hx : xs.size = mlo.size + 1 := hV.1.1
  obtain ⟨fv1, fv2, -⟩ := hV.2.2.2.2.1 j (by omega)
  obtain ⟨fw1, fw2, -⟩ := hV.2.2.2.2.1 (j + 1) (by omega)
  obtain ⟨fm1, fm2, -⟩ := hV.1.2.2.2 j hj
  exact cellValue_contains hc ⟨rfl, fv1, fv2, hu.1, hu.2⟩ ⟨rfl, fm1, fm2, hv.1, hv.2⟩
    ⟨rfl, fw1, fw2, hw.1, hw.2⟩

/-- The ends of the input intervals combine into the ends `L`, `U` of the rule's value on cell `j`,
which the value interval contains. -/
theorem value_ends {xs vlo vhi mlo mhi d4 : Array Float} {a b : Float}
    (hV : ValidSimpson xs vlo vhi mlo mhi d4 a b) {j : ℕ} (hj : j < mlo.size)
    (hc : (cellValue vlo[j]! vhi[j]! mlo[j]! mhi[j]! vlo[j + 1]! vhi[j + 1]!).status = 0) :
    Contains (cellValue vlo[j]! vhi[j]! mlo[j]! mhi[j]! vlo[j + 1]! vhi[j + 1]!)
        ((value vlo[j]!.toBits + 4 * value mlo[j]!.toBits + value vlo[j + 1]!.toBits) / 6) ∧
      Contains (cellValue vlo[j]! vhi[j]! mlo[j]! mhi[j]! vlo[j + 1]! vhi[j + 1]!)
        ((value vhi[j]!.toBits + 4 * value mhi[j]!.toBits + value vhi[j + 1]!.toBits) / 6) := by
  have hx : xs.size = mlo.size + 1 := hV.1.1
  have lv := (hV.2.2.2.2.1 j (by omega)).2.2
  have lw := (hV.2.2.2.2.1 (j + 1) (by omega)).2.2
  have lm := (hV.1.2.2.2 j hj).2.2
  exact ⟨value_contains hV hj hc ⟨le_rfl, lv⟩ ⟨le_rfl, lm⟩ ⟨le_rfl, lw⟩,
    value_contains hV hj hc ⟨lv, le_rfl⟩ ⟨lm, le_rfl⟩ ⟨lw, le_rfl⟩⟩

/-- On valid input with accepted values, the mesh and the values' arrays are valid input of
`integratePanels`. -/
theorem values_mesh {xs vlo vhi mlo mhi d4 : Array Float} {a b : Float} (h4 : mlo.size < 2 ^ 64)
    (hV : ValidSimpson xs vlo vhi mlo mhi d4 a b)
    (hok : ∀ k < mlo.size,
      (cellValue vlo[k]! vhi[k]! mlo[k]! mhi[k]! vlo[k + 1]! vhi[k + 1]!).status = 0) :
    Library.Numerics.Integration.ValidMesh xs (vLo vlo vhi mlo mhi mlo.size.toUInt64)
      (vHi vlo vhi mlo mhi mlo.size.toUInt64) a b := by
  obtain ⟨z1, z2, hg⟩ := values_of vlo vhi mlo mhi h4
  refine ⟨by rw [z1]; exact hV.1.1, by rw [z1, z2], hV.1.2.2.1, fun i hi => ?_⟩
  rw [z1] at hi
  obtain ⟨e1, e2⟩ := hg i hi
  obtain ⟨c, -⟩ := value_ends hV hi (hok i hi)
  rw [e1, e2]
  exact ⟨c.2.1, c.2.2.1, c.2.2.2.1.trans c.2.2.2.2⟩

/-- `widen` returns status 0 or 1. -/
theorem widen_status (s : Interval) (r : Float) :
    (widen s r).status = 0 ∨ (widen s r).status = 1 := by
  unfold widen add join
  split_ifs
  · left; rfl
  · right; rfl

/-- On valid input with an accepted remainder, the remainder bound is finite and at least
`ruleError`. -/
theorem errorSum_ruleError {xs vlo vhi mlo mhi d4 : Array Float} {a b : Float}
    (h4 : mlo.size < 2 ^ 64) (hV : ValidSimpson xs vlo vhi mlo mhi d4 a b)
    (hr : (errorSum xs d4 mlo.size.toUInt64).status = 0) :
    Finite (errorSum xs d4 mlo.size.toUInt64).value.toBits ∧
      ruleError xs d4 ≤ value (errorSum xs d4 mlo.size.toUInt64).value.toBits := by
  have hn : mlo.size.toUInt64.toNat = mlo.size := toNat_toUInt64 h4
  have hc : ∀ i < mlo.size.toUInt64.toNat, node xs i ≤ node xs (i + 1) ∧
      0 ≤ value d4[i]!.toBits := fun i hi => by
    rw [hn] at hi
    exact ⟨hV.1.2.2.1.2.2.2.2.2.2 i (by rw [hV.1.1]; omega), (hV.2.2.2.2.2 i hi).2⟩
  obtain ⟨f, l⟩ := errorSum_lower hc hr
  refine ⟨f, ?_⟩
  rw [hn] at l
  rw [ruleError, hV.2.2.2.1]
  exact l

/-- The status of `integrateSimpson` is 0, 1, or 3, and it is 3 exactly when the input is not
`ValidSimpson`, for arrays of fewer than `2^64` elements. -/
theorem integrateSimpson_status {xs vlo vhi mlo mhi d4 : Array Float} {a b : Float}
    (h1 : xs.size < 2 ^ 64) (h2 : vlo.size < 2 ^ 64) (h3 : vhi.size < 2 ^ 64)
    (h4 : mlo.size < 2 ^ 64) (h5 : mhi.size < 2 ^ 64) (h6 : d4.size < 2 ^ 64) :
    ((integrateSimpson xs vlo vhi mlo mhi d4 a b).status = 0 ∨
      (integrateSimpson xs vlo vhi mlo mhi d4 a b).status = 1 ∨
      (integrateSimpson xs vlo vhi mlo mhi d4 a b).status = 3) ∧
    ((integrateSimpson xs vlo vhi mlo mhi d4 a b).status = 3 ↔
      ¬ValidSimpson xs vlo vhi mlo mhi d4 a b) := by
  rw [integrateSimpson_eq]
  by_cases hv : validSimpson xs vlo vhi mlo mhi d4 a b = true
  · have hV := (validSimpson_iff h1 h2 h3 h4 h5 h6).mp hv
    rw [ite_eq_left hv]
    split_ifs
    · rcases widen_status (panels xs vlo vhi mlo mhi a b) (errorSum xs d4 mlo.size.toUInt64).value
        with h | h <;> simp [h, hV]
    · simp [hV]
  · rw [ite_eq_right hv]
    have : ¬ValidSimpson xs vlo vhi mlo mhi d4 a b := fun hV =>
      hv ((validSimpson_iff h1 h2 h3 h4 h5 h6).mpr hV)
    simp [this]

/-- An accepted result comes from valid input with accepted values, remainder, and panels, and is
the panels' interval widened by the remainder bound. -/
theorem integrateSimpson_accepted {xs vlo vhi mlo mhi d4 : Array Float} {a b : Float}
    (h1 : xs.size < 2 ^ 64) (h2 : vlo.size < 2 ^ 64) (h3 : vhi.size < 2 ^ 64)
    (h4 : mlo.size < 2 ^ 64) (h5 : mhi.size < 2 ^ 64) (h6 : d4.size < 2 ^ 64)
    (h : (integrateSimpson xs vlo vhi mlo mhi d4 a b).status = 0) :
    ValidSimpson xs vlo vhi mlo mhi d4 a b ∧
      (∀ k < mlo.size,
        (cellValue vlo[k]! vhi[k]! mlo[k]! mhi[k]! vlo[k + 1]! vhi[k + 1]!).status = 0) ∧
      (errorSum xs d4 mlo.size.toUInt64).status = 0 ∧
      (panels xs vlo vhi mlo mhi a b).status = 0 ∧
      integrateSimpson xs vlo vhi mlo mhi d4 a b =
        widen (panels xs vlo vhi mlo mhi a b) (errorSum xs d4 mlo.size.toUInt64).value := by
  have e := integrateSimpson_eq xs vlo vhi mlo mhi d4 a b
  rw [e] at h
  split_ifs at h with hv hok
  · simp only [Bool.and_eq_true, beq_iff_eq] at hok
    have hvo := valuesOk_iff.mp hok.1
    rw [toNat_toUInt64 h4] at hvo
    have hP := (add_sound h).1
    refine ⟨(validSimpson_iff h1 h2 h3 h4 h5 h6).mp hv, hvo, hok.2, hP, ?_⟩
    rw [e, ite_eq_left hv, ite_eq_left (by rw [hok.1, hok.2]; rfl)]
  · simp at h
  · simp at h

/-- The weights `hᵢ` as a vector, and the values `(f(xᵢ) + 4 f(mᵢ) + f(xᵢ₊₁))/6`. -/
noncomputable def widthVec (xs : Array Float) (n : ℕ) : Fin n → ℝ := fun i => width xs i

noncomputable def valueVec (f : ℝ → ℝ) (xs : Array Float) (n : ℕ) : Fin n → ℝ := fun i =>
  (f (node xs i) + 4 * f (mid xs i) + f (node xs (i + 1))) / 6

theorem widthVec_dot (f : ℝ → ℝ) (xs : Array Float) (n : ℕ) :
    widthVec xs n ⬝ᵥ valueVec f xs n =
      ∑ i ∈ Finset.range n, rule f (node xs i) (node xs (i + 1)) := by
  rw [← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [widthVec, valueVec, rule, width, mid]
  ring

/-- **Soundness.**  An accepted result comes from valid input and contains `∫ₐᵇ f` for every `f`
with `SimpsonBounds`. -/
theorem integrateSimpson_sound {xs vlo vhi mlo mhi d4 : Array Float} {a b : Float}
    (h1 : xs.size < 2 ^ 64) (h2 : vlo.size < 2 ^ 64) (h3 : vhi.size < 2 ^ 64)
    (h4 : mlo.size < 2 ^ 64) (h5 : mhi.size < 2 ^ 64) (h6 : d4.size < 2 ^ 64)
    (h : (integrateSimpson xs vlo vhi mlo mhi d4 a b).status = 0) :
    ValidSimpson xs vlo vhi mlo mhi d4 a b ∧
      ∀ f : ℝ → ℝ, SimpsonBounds f xs vlo vhi mlo mhi d4 →
        Contains (integrateSimpson xs vlo vhi mlo mhi d4 a b)
          (∫ t in (value a.toBits)..(value b.toBits), f t) := by
  obtain ⟨hV, hvo, hr, hP, e⟩ := integrateSimpson_accepted h1 h2 h3 h4 h5 h6 h
  obtain ⟨fr, lr⟩ := errorSum_ruleError h4 hV hr
  obtain ⟨z1, z2, hg⟩ := values_of vlo vhi mlo mhi h4
  have hM := values_mesh h4 hV hvo
  obtain ⟨-, hw, hP'⟩ := Library.Numerics.Integration.integratePanels_accepted h1
    (by rw [z1]; exact h4) (by rw [z2]; exact h4) hP
  have hw' := Library.Numerics.Integration.widthsOk_iff.mp hw
  rw [toNat_toUInt64 (by rw [z1]; exact h4)] at hw'
  obtain ⟨-, hwm⟩ := Library.Numerics.Integration.widths_valid (by rw [z1]; exact h4) hM hw'
  refine ⟨hV, fun f hf => ?_⟩
  have hP2 : (Library.Numerics.Integration.integratePanels xs (vLo vlo vhi mlo mhi mlo.size.toUInt64)
      (vHi vlo vhi mlo mhi mlo.size.toUInt64) a b).status = 0 := hP
  rw [hP'] at hP2
  have hz : (vLo vlo vhi mlo mhi mlo.size.toUInt64).size < 2 ^ 64 := by rw [z1]; exact h4
  have zw : (Library.Numerics.Integration.widthLo xs
      (vLo vlo vhi mlo mhi mlo.size.toUInt64).size.toUInt64).size = mlo.size := by
    rw [Library.Numerics.Integration.widthLo, LeanExe.Dialect.build_size, toNat_toUInt64 hz, z1]
  have zw' : (Library.Numerics.Integration.widthHi xs
      (vLo vlo vhi mlo mhi mlo.size.toUInt64).size.toUInt64).size = mlo.size := by
    rw [Library.Numerics.Integration.widthHi, LeanExe.Dialect.build_size, toNat_toUInt64 hz, z1]
  obtain ⟨-, hc⟩ := weightedSum_sound (by rw [zw]; exact h4) (by rw [zw']; exact h4) hz
    (by rw [z2]; exact h4) hP2
  set N := (Library.Numerics.Integration.widthLo xs
    (vLo vlo vhi mlo mhi mlo.size.toUInt64).size.toUInt64).size
  have hN : N = mlo.size := zw
  have hx : xs.size = mlo.size + 1 := hV.1.1
  have hwv : widthVec xs N ∈ Set.Icc (vec N (Library.Numerics.Integration.widthLo xs
      (vLo vlo vhi mlo mhi mlo.size.toUInt64).size.toUInt64))
      (vec N (Library.Numerics.Integration.widthHi xs
      (vLo vlo vhi mlo mhi mlo.size.toUInt64).size.toUInt64)) := by
    refine ⟨fun i => ?_, fun i => ?_⟩
    · exact (hwm i (by rw [z1, ← hN]; exact i.isLt)).1
    · exact (hwm i (by rw [z1, ← hN]; exact i.isLt)).2
  have hyv : valueVec f xs N ∈ Set.Icc (vec N (vLo vlo vhi mlo mhi mlo.size.toUInt64))
      (vec N (vHi vlo vhi mlo mhi mlo.size.toUInt64)) := by
    obtain ⟨fv, fm, -⟩ := hf
    have key : ∀ i : Fin N, Contains (cellValue vlo[i.val]! vhi[i.val]! mlo[i.val]! mhi[i.val]!
        vlo[i.val + 1]! vhi[i.val + 1]!) (valueVec f xs N i) := fun i => by
      have hi : i.val < mlo.size := i.isLt.trans_eq hN
      exact value_contains hV hi (hvo i hi) (fv i (by omega)) (fm i hi) (fv (i + 1) (by omega))
    refine ⟨fun i => ?_, fun i => ?_⟩
    · have hi : i.val < mlo.size := i.isLt.trans_eq hN
      simp only [vec, (hg i hi).1]
      exact (key i).2.2.2.1
    · have hi : i.val < mlo.size := i.isLt.trans_eq hN
      simp only [vec, (hg i hi).2]
      exact (key i).2.2.2.2
  have hS := hc _ hwv _ hyv (widthVec xs N ⬝ᵥ valueVec f xs N) (by simp [zero_lit_value.2])
  rw [← hP'] at hS
  rw [e]
  refine widen_contains (e ▸ h) fr hS ?_
  rw [widthVec_dot, hN]
  exact (integral_near_rule hV hf).1.trans lr

/-- **The exact range, widened.**  An accepted result has finite ordered ends, its lower end at
most `ruleLow - ruleError` and its upper end at least `ruleHigh + ruleError`. -/
theorem integrateSimpson_ends {xs vlo vhi mlo mhi d4 : Array Float} {a b : Float}
    (h1 : xs.size < 2 ^ 64) (h2 : vlo.size < 2 ^ 64) (h3 : vhi.size < 2 ^ 64)
    (h4 : mlo.size < 2 ^ 64) (h5 : mhi.size < 2 ^ 64) (h6 : d4.size < 2 ^ 64)
    (h : (integrateSimpson xs vlo vhi mlo mhi d4 a b).status = 0) :
    let res := integrateSimpson xs vlo vhi mlo mhi d4 a b
    Finite res.lo.toBits ∧ Finite res.hi.toBits ∧ value res.lo.toBits ≤ value res.hi.toBits ∧
      value res.lo.toBits ≤ ruleLow xs vlo mlo - ruleError xs d4 ∧
      ruleHigh xs vhi mhi + ruleError xs d4 ≤ value res.hi.toBits := by
  intro res
  obtain ⟨hV, hvo, hr, hP, e⟩ := integrateSimpson_accepted h1 h2 h3 h4 h5 h6 h
  obtain ⟨fr, lr⟩ := errorSum_ruleError h4 hV hr
  obtain ⟨z1, z2, hg⟩ := values_of vlo vhi mlo mhi h4
  obtain ⟨f1, f2, o, b1, b2⟩ := Library.Numerics.Integration.integratePanels_ends h1
    (by rw [z1]; exact h4) (by rw [z2]; exact h4) hP
  have hR0 := (ruleError_nonneg hV).trans lr
  set P := panels xs vlo vhi mlo mhi a b
  set R := (errorSum xs d4 mlo.size.toUInt64).value
  have hw : (widen P R).status = 0 := e ▸ h
  have cl := widen_contains hw fr (S := value P.lo.toBits) ⟨hP, f1, f2, le_rfl, o⟩
    (I := value P.lo.toBits - value R.toBits) (by
      rw [sub_sub_cancel_left, abs_neg, abs_of_nonneg hR0])
  have ch := widen_contains hw fr (S := value P.hi.toBits) ⟨hP, f1, f2, o, le_rfl⟩
    (I := value P.hi.toBits + value R.toBits) (by
      rw [add_sub_cancel_left, abs_of_nonneg hR0])
  have hx : xs.size = mlo.size + 1 := hV.1.1
  have hmh : mhi.size = mlo.size := hV.1.2.1
  have pl : Library.Numerics.Integration.panelLow xs (vLo vlo vhi mlo mhi mlo.size.toUInt64) ≤
      ruleLow xs vlo mlo := by
    unfold Library.Numerics.Integration.panelLow ruleLow
    rw [z1]
    refine Finset.sum_le_sum fun i hi => ?_
    have hi' := Finset.mem_range.mp hi
    rw [(hg i hi').1]
    have hwn := width_nonneg hV hi'
    have := mul_le_mul_of_nonneg_left (value_ends hV hi' (hvo i hi')).1.2.2.2.1 hwn
    linarith
  have ph : ruleHigh xs vhi mhi ≤
      Library.Numerics.Integration.panelHigh xs (vLo vlo vhi mlo mhi mlo.size.toUInt64)
        (vHi vlo vhi mlo mhi mlo.size.toUInt64) := by
    unfold Library.Numerics.Integration.panelHigh ruleHigh
    rw [z1, hmh]
    refine Finset.sum_le_sum fun i hi => ?_
    have hi' := Finset.mem_range.mp hi
    rw [(hg i hi').2]
    have hwn := width_nonneg hV hi'
    have := mul_le_mul_of_nonneg_left (value_ends hV hi' (hvo i hi')).2.2.2.2.2 hwn
    linarith
  simp only [res]
  rw [e]
  exact ⟨cl.2.1, cl.2.2.1, by linarith [cl.2.2.2.1, ch.2.2.2.2],
    by linarith [cl.2.2.2.1], by linarith [ch.2.2.2.2]⟩

end Library.Numerics.Integration.Simpson
