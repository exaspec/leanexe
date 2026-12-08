module

public import Library.Numerics.Interval.Relaxation.RealProof
public import Library.Numerics.Interval.Jets.TanhProof
public import Library.Numerics.LinearAlgebra.Interval.Affine.Proof

@[expose] public section

/-!
The soundness of the relaxation and its checker.  The intervals `slopeOn a b`, `gapAt α x`, and
`gapMV α a b` contain `tanh'` on the cell, `tanh x - α x`, and `tanh z - α z` on the cell
(`slopeOn_contains`, `gapAt_contains`, `gapMV_contains`), from the jet family's `encloses_tanhVal`
and `encloses_tanhSlope` and, for `gapMV`, the mean value theorem.  The inequality holds at every
point of a certified cell (`lowerOk_sound`, `upperOk_sound`) by `gap_monotoneOn` and
`gap_antitoneOn`, and `mem_cell` places every point of the partition's interval in a cell.
-/

namespace Library.Numerics.Interval.Relaxation

open Library.Numerics.Bounds Library.Numerics.Interval Library.Numerics.Interval.Jets
open Library.Numerics.Polynomial (Bounded point_bounded encloses_point)
open Library.Numerics.LinearAlgebra.Interval Library.Numerics.LinearAlgebra.Interval.Affine
open CodeLib.IEEE64 (value Finite)

set_option exponentiation.threshold 4096

/-! ### The intervals -/

theorem contains_cell {a b : Float} (fa : Finite a.toBits) (fb : Finite b.toBits) {z : ℝ}
    (h1 : value a.toBits ≤ z) (h2 : z ≤ value b.toBits) : Contains ⟨0, a, b⟩ z :=
  ⟨rfl, fa, fb, h1, h2⟩

theorem slopeOn_contains {a b : Float} (fa : Finite a.toBits) (fb : Finite b.toBits)
    (hs : (slopeOn a b).status = 0) {z : ℝ} (h1 : value a.toBits ≤ z) (h2 : z ≤ value b.toBits) :
    Contains (slopeOn a b) (1 - Real.tanh z ^ 2) := by
  have := encloses_tanhSlope (encloses_tanhVal (fun _ => contains_cell fa fb h1 h2))
    (abs_tanh_le_one z) hs
  rwa [pow_two]

theorem gapAt_contains {α x : Float} (hs : (gapAt α x).status = 0) :
    Contains (gapAt α x) (Real.tanh (value x.toBits) - value α.toBits * value x.toBits) :=
  encloses_sub (encloses_tanhVal (encloses_point x))
    (encloses_mul (encloses_point α) (encloses_point x)) hs

theorem gapMV_contains {α a b : Float} (fa : Finite a.toBits) (fb : Finite b.toBits)
    (hs : (gapMV α a b).status = 0) {z : ℝ} (h1 : value a.toBits ≤ z)
    (h2 : z ≤ value b.toBits) : Contains (gapMV α a b) (Real.tanh z - value α.toBits * z) := by
  obtain ⟨ξ, ξ1, ξ2, e⟩ := gap_mean_value (α := value α.toBits) h1
  rw [e]
  have hslope : Encloses (slopeOn a b) (1 - Real.tanh ξ ^ 2) := fun hs' =>
    slopeOn_contains fa fb hs' ξ1 (ξ2.trans h2)
  have hcell : Encloses (⟨0, a, b⟩ : Interval) z := fun _ => contains_cell fa fb h1 h2
  exact encloses_add (fun hs' => gapAt_contains hs')
    (encloses_mul (encloses_sub hslope (encloses_point α)) (encloses_sub hcell (encloses_point a)))
    hs

theorem atLeast_sound {β : Float} {I : Interval} (fβ : Finite β.toBits)
    (h : atLeast β I = true) {v : ℝ} (hv : I.status = 0 → Contains I v) : value β.toBits ≤ v := by
  unfold atLeast at h
  rw [Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨-, fl, -, hl, -⟩ := hv h.1
  exact ((le_iff_value fβ fl).mp (of_decide_eq_true h.2)).trans hl

theorem atMost_sound {β : Float} {I : Interval} (fβ : Finite β.toBits)
    (h : atMost β I = true) {v : ℝ} (hv : I.status = 0 → Contains I v) : v ≤ value β.toBits := by
  unfold atMost at h
  rw [Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨-, -, fh, -, hh⟩ := hv h.1
  exact hh.trans ((le_iff_value fh fβ).mp (of_decide_eq_true h.2))

theorem atLeast_status {β : Float} {I : Interval} (h : atLeast β I = true) : I.status = 0 := by
  unfold atLeast at h
  rw [Bool.and_eq_true, beq_iff_eq] at h
  exact h.1

theorem atMost_status {β : Float} {I : Interval} (h : atMost β I = true) : I.status = 0 := by
  unfold atMost at h
  rw [Bool.and_eq_true, beq_iff_eq] at h
  exact h.1

/-- The slope bounds of an accepted `slopeOn` hold at every point of the cell. -/
theorem slope_bounds {a b : Float} (fa : Finite a.toBits) (fb : Finite b.toBits)
    (hab : value a.toBits ≤ value b.toBits) (hs : (slopeOn a b).status = 0) :
    Finite (slopeOn a b).lo.toBits ∧ Finite (slopeOn a b).hi.toBits ∧
      ∀ z, value a.toBits ≤ z → z ≤ value b.toBits →
        value (slopeOn a b).lo.toBits ≤ 1 - Real.tanh z ^ 2 ∧
        1 - Real.tanh z ^ 2 ≤ value (slopeOn a b).hi.toBits := by
  obtain ⟨-, fl, fh, -⟩ := slopeOn_contains fa fb hs le_rfl hab
  exact ⟨fl, fh, fun z h1 h2 => ⟨(slopeOn_contains fa fb hs h1 h2).2.2.2.1,
    (slopeOn_contains fa fb hs h1 h2).2.2.2.2⟩⟩

/-! ### The cells -/

/-- **A certified lower line.**  `lowerOk α β a b` gives `α z + β ≤ tanh z` on `[a, b]`. -/
theorem lowerOk_sound {α β a b : Float} (fα : Finite α.toBits) (fβ : Finite β.toBits)
    (fa : Finite a.toBits) (fb : Finite b.toBits) (hab : value a.toBits ≤ value b.toBits)
    (h : lowerOk α β a b = true) {z : ℝ} (h1 : value a.toBits ≤ z) (h2 : z ≤ value b.toBits) :
    value α.toBits * z + value β.toBits ≤ Real.tanh z := by
  unfold lowerOk at h
  dsimp only at h
  by_cases c1 : ((slopeOn a b).status == 0 && α ≤ (slopeOn a b).lo) = true
  · rw [ite_eq_left c1] at h
    rw [Bool.and_eq_true, beq_iff_eq] at c1
    obtain ⟨fl, -, hsl⟩ := slope_bounds fa fb hab c1.1
    have hα : value α.toBits ≤ value (slopeOn a b).lo.toBits :=
      (le_iff_value fα fl).mp (of_decide_eq_true c1.2)
    have hm := gap_monotoneOn (α := value α.toBits) (a := value a.toBits) (b := value b.toBits)
      fun w w1 w2 => hα.trans (hsl w w1 w2).1
    have e := hm ⟨le_rfl, hab⟩ ⟨h1, h2⟩ h1
    have hb := atLeast_sound fβ h gapAt_contains
    simp only at e
    linarith
  · rw [ite_eq_right c1] at h
    by_cases c2 : ((slopeOn a b).status == 0 && (slopeOn a b).hi ≤ α) = true
    · rw [ite_eq_left c2] at h
      rw [Bool.and_eq_true, beq_iff_eq] at c2
      obtain ⟨-, fh, hsl⟩ := slope_bounds fa fb hab c2.1
      have hα : value (slopeOn a b).hi.toBits ≤ value α.toBits :=
        (le_iff_value fh fα).mp (of_decide_eq_true c2.2)
      have hm := gap_antitoneOn (α := value α.toBits) (a := value a.toBits) (b := value b.toBits)
        fun w w1 w2 => (hsl w w1 w2).2.trans hα
      have e := hm ⟨h1, h2⟩ ⟨hab, le_rfl⟩ h2
      have hb := atLeast_sound fβ h gapAt_contains
      simp only at e
      linarith
    · rw [ite_eq_right c2] at h
      have hb := atLeast_sound fβ h fun hs => gapMV_contains fa fb hs h1 h2
      linarith

/-- **A certified upper line.**  `upperOk α β a b` gives `tanh z ≤ α z + β` on `[a, b]`. -/
theorem upperOk_sound {α β a b : Float} (fα : Finite α.toBits) (fβ : Finite β.toBits)
    (fa : Finite a.toBits) (fb : Finite b.toBits) (hab : value a.toBits ≤ value b.toBits)
    (h : upperOk α β a b = true) {z : ℝ} (h1 : value a.toBits ≤ z) (h2 : z ≤ value b.toBits) :
    Real.tanh z ≤ value α.toBits * z + value β.toBits := by
  unfold upperOk at h
  dsimp only at h
  by_cases c1 : ((slopeOn a b).status == 0 && α ≤ (slopeOn a b).lo) = true
  · rw [ite_eq_left c1] at h
    rw [Bool.and_eq_true, beq_iff_eq] at c1
    obtain ⟨fl, -, hsl⟩ := slope_bounds fa fb hab c1.1
    have hα : value α.toBits ≤ value (slopeOn a b).lo.toBits :=
      (le_iff_value fα fl).mp (of_decide_eq_true c1.2)
    have hm := gap_monotoneOn (α := value α.toBits) (a := value a.toBits) (b := value b.toBits)
      fun w w1 w2 => hα.trans (hsl w w1 w2).1
    have e := hm ⟨h1, h2⟩ ⟨hab, le_rfl⟩ h2
    have hb := atMost_sound fβ h gapAt_contains
    simp only at e
    linarith
  · rw [ite_eq_right c1] at h
    by_cases c2 : ((slopeOn a b).status == 0 && (slopeOn a b).hi ≤ α) = true
    · rw [ite_eq_left c2] at h
      rw [Bool.and_eq_true, beq_iff_eq] at c2
      obtain ⟨-, fh, hsl⟩ := slope_bounds fa fb hab c2.1
      have hα : value (slopeOn a b).hi.toBits ≤ value α.toBits :=
        (le_iff_value fh fα).mp (of_decide_eq_true c2.2)
      have hm := gap_antitoneOn (α := value α.toBits) (a := value a.toBits) (b := value b.toBits)
        fun w w1 w2 => (hsl w w1 w2).2.trans hα
      have e := hm ⟨le_rfl, hab⟩ ⟨h1, h2⟩ h1
      have hb := atMost_sound fβ h gapAt_contains
      simp only at e
      linarith
    · rw [ite_eq_right c2] at h
      have hb := atMost_sound fβ h fun hs => gapMV_contains fa fb hs h1 h2
      linarith

/-! ### The checker -/

theorem validCheck_iff {x : Array Float} {aL bL aU bU : Float} (hx : x.size < 2 ^ 64) :
    validCheck x aL bL aU bU = true ↔ ValidCheck x aL bL aU bU := by
  unfold validCheck ValidCheck
  have hs : x.size.toUInt64.toNat = x.size := toNat_toUInt64 hx
  by_cases hc : (2 ≤ x.size.toUInt64 && x.size.toUInt64 < 536870912) = true
  · rw [ite_eq_left hc]
    rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq, UInt64.le_iff_toNat_le,
      UInt64.lt_iff_toNat_lt, hs] at hc
    obtain ⟨h2, h29⟩ := hc
    have h2' : (2 : UInt64).toNat = 2 := rfl
    rw [h2'] at h2
    have h29' : (536870912 : UInt64).toNat = 2 ^ 29 := rfl
    rw [h29'] at h29
    have hsub : (x.size.toUInt64 - 1).toNat = x.size - 1 := by
      rw [UInt64.toNat_sub_of_le _ _ (by rw [UInt64.le_iff_toNat_le, hs]; simp; omega), hs]; rfl
    rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true,
      finite_iff, finite_iff, finite_iff, finite_iff, allFinite_iff hx,
      LeanExe.Dialect.loop_and_iff, hsub]
    constructor
    · rintro ⟨⟨⟨⟨⟨fa, fb⟩, fc⟩, fd⟩, fx⟩, hord⟩
      refine ⟨h2, h29, fa, fb, fc, fd, fx, fun i hi => ?_⟩
      have := hord i (by omega)
      rw [decide_eq_true_eq] at this
      have e1 : (UInt64.ofNat i).toNat = i := ofNat_toNat (by omega)
      have e2 : (UInt64.ofNat i + 1).toNat = i + 1 := by
        rw [UInt64.toNat_add, e1]; simp; omega
      rw [e1, e2] at this
      exact (le_iff_value (fx i (by omega)) (fx (i + 1) hi)).mp this
    · rintro ⟨-, -, fa, fb, fc, fd, fx, hord⟩
      refine ⟨⟨⟨⟨⟨fa, fb⟩, fc⟩, fd⟩, fx⟩, fun i hi => ?_⟩
      rw [decide_eq_true_eq]
      have e1 : (UInt64.ofNat i).toNat = i := ofNat_toNat (by omega)
      have e2 : (UInt64.ofNat i + 1).toNat = i + 1 := by
        rw [UInt64.toNat_add, e1]; simp; omega
      rw [e1, e2]
      exact (le_iff_value (fx i (by omega)) (fx (i + 1) (by omega))).mpr (hord i (by omega))
  · rw [ite_eq_right hc]
    simp only [Bool.false_eq_true, false_iff]
    rintro ⟨h2, h29, -⟩
    apply hc
    rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq, UInt64.le_iff_toNat_le,
      UInt64.lt_iff_toNat_lt, hs]
    exact ⟨h2, h29⟩

theorem cellsOk_iff {x : Array Float} {aL bL aU bU : Float} (h2 : 2 ≤ x.size)
    (h29 : x.size < 2 ^ 29) :
    cellsOk x aL bL aU bU = true ↔ ∀ i, i + 1 < x.size →
      lowerOk aL bL x[i]! x[i + 1]! = true ∧ upperOk aU bU x[i]! x[i + 1]! = true := by
  have hs : x.size.toUInt64.toNat = x.size := toNat_toUInt64 (by omega)
  have hsub : (x.size.toUInt64 - 1).toNat = x.size - 1 := by
    rw [UInt64.toNat_sub_of_le _ _ (by rw [UInt64.le_iff_toNat_le, hs]; simp; omega), hs]; rfl
  unfold cellsOk
  have key : (LeanExe.loop (x.size.toUInt64 - 1) true fun i ok =>
      ok && lowerOk aL bL x[i.toNat]! x[(i + 1).toNat]! && upperOk aU bU x[i.toNat]!
        x[(i + 1).toNat]!) = LeanExe.loop (x.size.toUInt64 - 1) true fun i ok =>
      ok && (lowerOk aL bL x[i.toNat]! x[(i + 1).toNat]! && upperOk aU bU x[i.toNat]!
        x[(i + 1).toNat]!) := by
    apply LeanExe.Dialect.loop_congr
    intro k _ s
    rw [Bool.and_assoc]
  rw [key, LeanExe.Dialect.loop_and_iff, hsub]
  constructor
  · intro H i hi
    have := H i (by omega)
    have e1 : (UInt64.ofNat i).toNat = i := ofNat_toNat (by omega)
    have e2 : (UInt64.ofNat i + 1).toNat = i + 1 := by rw [UInt64.toNat_add, e1]; simp; omega
    rw [e1, e2, Bool.and_eq_true] at this
    exact this
  · intro H i hi
    have e1 : (UInt64.ofNat i).toNat = i := ofNat_toNat (by omega)
    have e2 : (UInt64.ofNat i + 1).toNat = i + 1 := by rw [UInt64.toNat_add, e1]; simp; omega
    rw [e1, e2, Bool.and_eq_true]
    exact H i (by omega)

/-- **The checker.**  `tanhCheck` meets `TanhCheckSpec` on arrays of fewer than `2^64`
elements. -/
theorem tanhCheck_spec {x : Array Float} {aL bL aU bU : Float} (hx : x.size < 2 ^ 64) :
    TanhCheckSpec x aL bL aU bU (tanhCheck x aL bL aU bU) := by
  unfold TanhCheckSpec tanhCheck
  by_cases hv : validCheck x aL bL aU bU = true
  · rw [ite_eq_left hv]
    have hV := (validCheck_iff hx).mp hv
    obtain ⟨h2, h29, fa, fb, fc, fd, fx, hord⟩ := id hV
    by_cases hc : cellsOk x aL bL aU bU = true
    · rw [ite_eq_left hc]
      refine ⟨Or.inl rfl, ⟨fun h => absurd h (by decide), fun h => absurd hV h⟩, fun _ =>
        ⟨hV, fun z z1 z2 => ?_⟩⟩
      have hcells := (cellsOk_iff h2 h29).mp hc
      obtain ⟨i, hi, c1, c2⟩ := mem_cell (x := fun k => value x[k]!.toBits) (z := z)
        (x.size - 1) (by omega) z1 z2
      obtain ⟨lo, up⟩ := hcells i (by omega)
      exact ⟨lowerOk_sound fa fb (fx i (by omega)) (fx (i + 1) (by omega)) (hord i (by omega))
        lo c1 c2, upperOk_sound fc fd (fx i (by omega)) (fx (i + 1) (by omega))
        (hord i (by omega)) up c1 c2⟩
    · rw [ite_eq_right hc]
      exact ⟨Or.inr (Or.inl rfl), ⟨fun h => absurd h (by decide), fun h => absurd hV h⟩,
        fun h => absurd h (by decide)⟩
  · rw [ite_eq_right hv]
    exact ⟨Or.inr (Or.inr rfl), ⟨fun _ hV => hv ((validCheck_iff hx).mpr hV), fun _ => rfl⟩,
      fun h => absurd h (by decide)⟩

/-! ### The constructor -/

theorem tanhVal_bounded {I : Interval} {x : ℝ} (hc : Contains I x) :
    Bounded (tanhVal I) 1 ∧ Contains (tanhVal I) (Real.tanh x) := by
  have ta := tanhI_accepted hc
  have ct : Contains (tanhI I) (Real.tanh x) := (tanhI_sound ta).2 _ hc
  have ht := abs_le.mp (abs_tanh_le_one x)
  have hy : Bounded (tanhVal I) 1 :=
    clamp_bounded ct neg_one_lit.1 one_value.1 (by rw [neg_one_lit.2]; exact ht.1)
      (by rw [one_value.2]; exact ht.2) (by rw [neg_one_lit.2]; norm_num)
      (by rw [one_value.2]; norm_num)
  exact ⟨hy, encloses_tanhVal (fun _ => hc) hy.1⟩

theorem tanhSlope_bounded {y : Interval} {t : ℝ} (hy : Bounded y 1) (cy : Contains y t)
    (ht : |t| ≤ 1) : Bounded (tanhSlope y) 1 := by
  have hsq : Bounded (sq y) (2 * (1 * 1) + 1) :=
    bmul (abs_bounded hy) (abs_bounded hy) (by norm_num)
  have h1 : Bounded (point 1.0) 1 := by
    have := point_bounded one_value.1
    rwa [one_value.2, abs_one] at this
  have hs0 := bsub h1 hsq (by norm_num)
  have cs0 : Contains (sub (point 1.0) (sq y)) (1 - t * t) :=
    encloses_sub encloses_one (encloses_sq (fun _ => cy)) hs0.1
  have htt : t * t ≤ 1 := by nlinarith [abs_mul_abs_self t, abs_nonneg t]
  exact clamp_bounded cs0 zero_lit_value.1 one_value.1
    (by rw [zero_lit_value.2]; linarith)
    (by rw [one_value.2]; linarith [mul_self_nonneg t])
    (by rw [zero_lit_value.2]; norm_num) (by rw [one_value.2]; norm_num)

theorem slopeOn_bounded {a b : Float} (fa : Finite a.toBits) (fb : Finite b.toBits)
    (hab : value a.toBits ≤ value b.toBits) : Bounded (slopeOn a b) 1 := by
  obtain ⟨hy, cy⟩ := tanhVal_bounded (contains_cell fa fb le_rfl hab)
  exact tanhSlope_bounded hy cy (abs_tanh_le_one _)

theorem gapAt_bounded {α x : Float} (fα : Finite α.toBits) (fx : Finite x.toBits)
    (hα : |value α.toBits| ≤ 1) (hx : |value x.toBits| ≤ 2 ^ 500) :
    (gapAt α x).status = 0 := by
  obtain ⟨hy, -⟩ := tanhVal_bounded (point_sound (by rw [point_eq_of fx])).2
  have hm := bmul ((point_bounded fα).mono hα) ((point_bounded fx).mono hx) (by norm_num)
  exact (bsub hy hm (by norm_num)).1

theorem lowerOk_first {α β a b : Float} (hs : (slopeOn a b).status = 0)
    (h : α ≤ (slopeOn a b).lo) : lowerOk α β a b = atLeast β (gapAt α a) := by
  unfold lowerOk
  dsimp only
  rw [ite_eq_left (by rw [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]; exact ⟨hs, h⟩)]

theorem upperOk_first {α β a b : Float} (hs : (slopeOn a b).status = 0)
    (h : α ≤ (slopeOn a b).lo) : upperOk α β a b = atMost β (gapAt α b) := by
  unfold upperOk
  dsimp only
  rw [ite_eq_left (by rw [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]; exact ⟨hs, h⟩)]

theorem pair_get0 (l u : Float) : (#[l, u] : Array Float)[0]! = l := by simp

theorem pair_get1 (l u : Float) : (#[l, u] : Array Float)[0 + 1]! = u := by simp

/-- **The checker accepts the constructor's relaxation** on the partition `[l, u]`. -/
theorem relax_check {l u : Float} (fl : Finite l.toBits) (fu : Finite u.toBits)
    (hle : value l.toBits ≤ value u.toBits) {s L U : Interval} (es : s = slopeOn l u)
    (eL : L = gapAt s.lo l) (eU : U = gapAt s.lo u) (ss : s.status = 0) (sL : L.status = 0)
    (sU : U.status = 0) : tanhCheck #[l, u] s.lo L.lo s.lo U.hi = 0 := by
  obtain ⟨fsl, -, -⟩ := slope_bounds fl fu hle (es ▸ ss)
  rw [← es] at fsl
  obtain ⟨-, fLl, -, -⟩ := gapAt_contains (eL ▸ sL)
  obtain ⟨-, -, fUh, -⟩ := gapAt_contains (eU ▸ sU)
  rw [← eL] at fLl
  rw [← eU] at fUh
  have hV : ValidCheck #[l, u] s.lo L.lo s.lo U.hi := by
    refine ⟨by simp, by simp, fsl, fLl, fsl, fUh, fun i hi => ?_, fun i hi => ?_⟩
    · simp only [List.size_toArray, List.length_cons, List.length_nil] at hi
      interval_cases i
      · rw [pair_get0]; exact fl
      · have := pair_get1 l u; simp only [zero_add] at this; rw [this]; exact fu
    · simp only [List.size_toArray, List.length_cons, List.length_nil] at hi
      have : i = 0 := by omega
      subst this
      rw [pair_get0, pair_get1]
      exact hle
  have hrefl : s.lo ≤ s.lo := (le_iff_value fsl fsl).mpr le_rfl
  have hc : cellsOk #[l, u] s.lo L.lo s.lo U.hi = true := by
    refine (cellsOk_iff (by simp) (by simp)).mpr fun i hi => ?_
    simp only [List.size_toArray, List.length_cons, List.length_nil] at hi
    have : i = 0 := by omega
    subst this
    rw [pair_get0, pair_get1]
    have ss' : (slopeOn l u).status = 0 := by rw [← es]; exact ss
    have hr' : s.lo ≤ (slopeOn l u).lo := by rw [← es]; exact hrefl
    constructor
    · rw [lowerOk_first ss' hr', ← eL]
      unfold atLeast
      rw [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]
      exact ⟨sL, (le_iff_value fLl fLl).mpr le_rfl⟩
    · rw [upperOk_first ss' hr', ← eU]
      unfold atMost
      rw [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]
      exact ⟨sU, (le_iff_value fUh fUh).mpr le_rfl⟩
  unfold tanhCheck
  rw [ite_eq_left ((validCheck_iff (by simp)).mpr hV), ite_eq_left hc]

theorem tanhRelax_valid {l u : Float} (hv : (finite l && finite u && l ≤ u) = true) :
    Finite l.toBits ∧ Finite u.toBits ∧ value l.toBits ≤ value u.toBits := by
  rw [Bool.and_eq_true, Bool.and_eq_true, finite_iff, finite_iff, decide_eq_true_eq] at hv
  exact ⟨hv.1.1, hv.1.2, (le_iff_value hv.1.1 hv.1.2).mp hv.2⟩

theorem tanhRelax_valid' {l u : Float} (fl : Finite l.toBits) (fu : Finite u.toBits)
    (hle : value l.toBits ≤ value u.toBits) : (finite l && finite u && l ≤ u) = true := by
  rw [Bool.and_eq_true, Bool.and_eq_true, finite_iff, finite_iff, decide_eq_true_eq]
  exact ⟨⟨fl, fu⟩, (le_iff_value fl fu).mpr hle⟩

theorem tanhRelax_eq {l u : Float} (hv : (finite l && finite u && l ≤ u) = true) :
    tanhRelax l u = relaxOf (slopeOn l u) (gapAt (slopeOn l u).lo l) (gapAt (slopeOn l u).lo u) := by
  unfold tanhRelax; rw [ite_eq_left hv]

theorem relaxOf_cases (s L U : Interval) :
    (s.status = 0 ∧ L.status = 0 ∧ U.status = 0 ∧ relaxOf s L U = ⟨0, s.lo, L.lo, s.lo, U.hi⟩) ∨
      (¬(s.status = 0 ∧ L.status = 0 ∧ U.status = 0) ∧
        relaxOf s L U = ⟨1, 0.0, 0.0, 0.0, 0.0⟩) := by
  unfold relaxOf
  by_cases h : (s.status == 0 && L.status == 0 && U.status == 0) = true
  · rw [ite_eq_left h]
    rw [Bool.and_eq_true, Bool.and_eq_true, beq_iff_eq, beq_iff_eq, beq_iff_eq] at h
    exact Or.inl ⟨h.1.1, h.1.2, h.2, rfl⟩
  · rw [ite_eq_right h]
    refine Or.inr ⟨fun ⟨a, b, c⟩ => h ?_, rfl⟩
    rw [Bool.and_eq_true, Bool.and_eq_true, beq_iff_eq, beq_iff_eq, beq_iff_eq]
    exact ⟨⟨a, b⟩, c⟩

/-- The facts of an accepted relaxation from its three accepted intervals. -/
theorem relax_facts {l u : Float} (fl : Finite l.toBits) (fu : Finite u.toBits)
    (hle : value l.toBits ≤ value u.toBits) {s L U : Interval} (es : s = slopeOn l u)
    (eL : L = gapAt s.lo l) (eU : U = gapAt s.lo u) (ss : s.status = 0) (sL : L.status = 0)
    (sU : U.status = 0) :
    Finite s.lo.toBits ∧ Finite L.lo.toBits ∧ Finite U.hi.toBits ∧
      (∀ z, value l.toBits ≤ z → z ≤ value u.toBits → value s.lo.toBits ≤ 1 - Real.tanh z ^ 2) ∧
      Relaxes (value l.toBits) (value u.toBits) (value s.lo.toBits) (value L.lo.toBits)
        (value s.lo.toBits) (value U.hi.toBits) := by
  obtain ⟨fsl, -, hsl⟩ := slope_bounds fl fu hle (es ▸ ss)
  rw [← es] at fsl hsl
  have cL := gapAt_contains (eL ▸ sL)
  have cU := gapAt_contains (eU ▸ sU)
  rw [← eL] at cL
  rw [← eU] at cU
  exact ⟨fsl, cL.2.1, cU.2.2.1, fun z z1 z2 => (hsl z z1 z2).1,
    relaxes_parallel (fun z z1 z2 => (hsl z z1 z2).1) cL.2.2.2.1 cU.2.2.2.2⟩

/-- The three intervals of `tanhRelax` are accepted for finite `l ≤ u` of magnitude at most
`2^500`. -/
theorem relax_accepts {l u : Float} (fl : Finite l.toBits) (fu : Finite u.toBits)
    (hle : value l.toBits ≤ value u.toBits) (hl : |value l.toBits| ≤ 2 ^ 500)
    (hu : |value u.toBits| ≤ 2 ^ 500) {s L U : Interval} (es : s = slopeOn l u)
    (eL : L = gapAt s.lo l) (eU : U = gapAt s.lo u) :
    s.status = 0 ∧ L.status = 0 ∧ U.status = 0 := by
  have hs := slopeOn_bounded fl fu hle
  rw [← es] at hs
  have hα : |value s.lo.toBits| ≤ 1 := hs.2.2.2.1
  exact ⟨hs.1, eL ▸ gapAt_bounded hs.2.1 fl hα hl, eU ▸ gapAt_bounded hs.2.1 fu hα hu⟩

/-- **The constructor.**  `tanhRelax` meets `TanhRelaxSpec`. -/
theorem tanhRelax_spec (l u : Float) : TanhRelaxSpec l u (tanhRelax l u) := by
  unfold TanhRelaxSpec
  by_cases hv : (finite l && finite u && l ≤ u) = true
  · obtain ⟨fl, fu, hle⟩ := tanhRelax_valid hv
    rw [tanhRelax_eq hv]
    obtain ⟨s, es⟩ : ∃ s, s = slopeOn l u := ⟨_, rfl⟩
    obtain ⟨L, eL⟩ : ∃ L, L = gapAt s.lo l := ⟨_, rfl⟩
    obtain ⟨U, eU⟩ : ∃ U, U = gapAt s.lo u := ⟨_, rfl⟩
    rw [← es, ← eL, ← eU]
    rcases relaxOf_cases s L U with ⟨ss, sL, sU, e⟩ | ⟨hne, e⟩
    · rw [e]
      obtain ⟨f1, f2, f3, hsl, hrel⟩ := relax_facts fl fu hle es eL eU ss sL sU
      exact ⟨Or.inl rfl, ⟨fun h => by simp at h, fun h => absurd ⟨fl, fu, hle⟩ h⟩,
        fun _ => ⟨f1, f2, f3, rfl, hsl, hrel⟩, fun _ _ _ _ _ => rfl⟩
    · rw [e]
      exact ⟨Or.inr (Or.inl rfl), ⟨fun h => by simp at h, fun h => absurd ⟨fl, fu, hle⟩ h⟩,
        fun h => by simp at h, fun _ _ _ hl hu =>
          absurd (relax_accepts fl fu hle hl hu es eL eU) hne⟩
  · have e : tanhRelax l u = ⟨3, 0.0, 0.0, 0.0, 0.0⟩ := by
      unfold tanhRelax; rw [ite_eq_right hv]
    rw [e]
    exact ⟨Or.inr (Or.inr rfl), ⟨fun _ ⟨fl, fu, hle⟩ => hv (tanhRelax_valid' fl fu hle),
      fun _ => rfl⟩, fun h => by simp at h,
      fun fl fu hle _ _ => absurd (tanhRelax_valid' fl fu hle) hv⟩

/-- An accepted `tanhRelax l u` has the slope `(slopeOn l u).lo`, the lower intercept
`(gapAt α l).lo`, and the upper intercept `(gapAt α u).hi`. -/
theorem tanhRelax_parts {l u : Float} (h : (tanhRelax l u).status = 0) :
    (tanhRelax l u).aL = (slopeOn l u).lo ∧ (tanhRelax l u).aU = (slopeOn l u).lo ∧
      (tanhRelax l u).bL = (gapAt (slopeOn l u).lo l).lo ∧
      (tanhRelax l u).bU = (gapAt (slopeOn l u).lo u).hi := by
  by_cases hv : (finite l && finite u && l ≤ u) = true
  · rw [tanhRelax_eq hv] at h ⊢
    obtain ⟨s, es⟩ : ∃ s, s = slopeOn l u := ⟨_, rfl⟩
    obtain ⟨L, eL⟩ : ∃ L, L = gapAt s.lo l := ⟨_, rfl⟩
    obtain ⟨U, eU⟩ : ∃ U, U = gapAt s.lo u := ⟨_, rfl⟩
    rw [← es, ← eL, ← eU] at h ⊢
    rcases relaxOf_cases s L U with ⟨-, -, -, e⟩ | ⟨-, e⟩
    · rw [e]; exact ⟨rfl, rfl, rfl, rfl⟩
    · rw [e] at h; exact absurd h (by simp)
  · have e : tanhRelax l u = ⟨3, 0.0, 0.0, 0.0, 0.0⟩ := by
      unfold tanhRelax; rw [ite_eq_right hv]
    rw [e] at h
    exact absurd h (by simp)

/-- **The checker accepts the constructor's relaxation.**  An accepted `tanhRelax l u` passes
`tanhCheck` on the partition `[l, u]`. -/
theorem tanhCheck_tanhRelax {l u : Float} (h : (tanhRelax l u).status = 0) :
    tanhCheck #[l, u] (tanhRelax l u).aL (tanhRelax l u).bL (tanhRelax l u).aU
      (tanhRelax l u).bU = 0 := by
  by_cases hv : (finite l && finite u && l ≤ u) = true
  · obtain ⟨fl, fu, hle⟩ := tanhRelax_valid hv
    obtain ⟨e1, e2, e3, e4⟩ := tanhRelax_parts h
    rw [e1, e2, e3, e4]
    rw [tanhRelax_eq hv] at h
    obtain ⟨s, es⟩ : ∃ s, s = slopeOn l u := ⟨_, rfl⟩
    obtain ⟨L, eL⟩ : ∃ L, L = gapAt s.lo l := ⟨_, rfl⟩
    obtain ⟨U, eU⟩ : ∃ U, U = gapAt s.lo u := ⟨_, rfl⟩
    rw [← es, ← eL, ← eU] at h ⊢
    rcases relaxOf_cases s L U with ⟨ss, sL, sU, -⟩ | ⟨-, e⟩
    · exact relax_check fl fu hle es eL eU ss sL sU
    · rw [e] at h; exact absurd h (by simp)
  · have e : tanhRelax l u = ⟨3, 0.0, 0.0, 0.0, 0.0⟩ := by
      unfold tanhRelax; rw [ite_eq_right hv]
    rw [e] at h
    exact absurd h (by simp)

end Library.Numerics.Interval.Relaxation
