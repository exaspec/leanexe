module

public import Library.Numerics.Interval.Jets.SharpFactor

@[expose] public section

/-!
`tanhSlope` and `sharpCurv` on an accepted value interval `y` within `[-1, 1]`: both are
accepted, contain the factor at every point of `y`, and are `Wit`, so that each end lies within
`2^-49` or `2^-46` of the factor's value at a point of `y`.  The witnesses of `tanhSlope` come from
those of `sq` (`sq_facts`); those of `sharpCurv` are the values at the ends of `y` (`curvAt_near`)
and the bracketed critical values `∓4/(3√3)` at points of `y` within one unit of `±1/√3`
(`near_crit`).  Containment follows from the ranges of `SharpReal.lean`.
-/

namespace Library.Numerics.Interval.Jets

open CodeLib.IEEE64 (value Finite)
open LeanExe.ProofKit Library.Numerics.Bounds Library.Numerics.Interval
open Library.Numerics.Polynomial (Bounded point_bounded)

set_option exponentiation.threshold 4096

/-- The hull with `P` when `c` holds. -/
theorem maybe_hull {E P : Interval} {c : Bool} {f : ℝ → ℝ} {a b ε : ℝ} (hE : Wit E f a b ε)
    (hP : c = true → Wit P f a b ε) :
    Wit (if c = true then hull2 E P else E) f a b ε ∧
      lo (if c = true then hull2 E P else E) ≤ lo E ∧
      hi E ≤ hi (if c = true then hull2 E P else E) ∧
      (c = true → lo (if c = true then hull2 E P else E) ≤ lo P ∧
        hi P ≤ hi (if c = true then hull2 E P else E)) := by
  by_cases hc : c = true
  · rw [ite_eq_left hc]
    have wP := hP hc
    obtain ⟨sE, f1, f2, -, -⟩ := id hE
    obtain ⟨sP, g1, g2, -, -⟩ := id wP
    obtain ⟨-, -, -, vl, vh⟩ := hull2_ends sE f1 f2 sP g1 g2
    rw [vl, vh]
    exact ⟨hE.hull wP, min_le_left _ _, le_max_left _ _,
      fun _ => ⟨min_le_right _ _, le_max_right _ _⟩⟩
  · rw [ite_eq_right hc]
    exact ⟨hE, le_rfl, le_rfl, fun h => absurd h hc⟩

theorem crit_test {y : Interval} (fl : Finite y.lo.toBits) (fh : Finite y.hi.toBits) :
    (y.lo ≤ critHi && critLo ≤ y.hi) = true ↔
      lo y ≤ value critHi.toBits ∧ value critLo.toBits ≤ hi y := by
  rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq, le_iff_value fl critHi_value.1,
    le_iff_value critLo_value.1 fh]
  rfl

theorem neg_crit_test {y : Interval} (fl : Finite y.lo.toBits) (fh : Finite y.hi.toBits) :
    (y.lo ≤ -critLo && -critHi ≤ y.hi) = true ↔
      lo y ≤ -value critLo.toBits ∧ -value critHi.toBits ≤ hi y := by
  obtain ⟨n1, v1⟩ := neg_value critLo_value.1
  obtain ⟨n2, v2⟩ := neg_value critHi_value.1
  rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq, le_iff_value fl n1,
    le_iff_value n2 fh, v1, v2]
  rfl

/-- The facts of `tanhSlope` on an accepted interval within `[-1, 1]`. -/
theorem tanhSlope_facts {y : Interval} (hy : Proper y) (h1 : -1 ≤ lo y) (h2 : hi y ≤ 1) :
    (tanhSlope y).status = 0 ∧ 0 ≤ lo (tanhSlope y) ∧ hi (tanhSlope y) ≤ 1 ∧
      (∀ t ∈ Set.Icc (lo y) (hi y), lo (tanhSlope y) ≤ slopeOf t ∧ slopeOf t ≤ hi (tanhSlope y)) ∧
      Wit (tanhSlope y) slopeOf (lo y) (hi y) (1 / 2 ^ 49) := by
  have hy' := hy
  obtain ⟨sy, fyl, fyh, hle⟩ := hy
  have hb : Bounded y 1 :=
    ⟨sy, fyl, fyh, abs_le.mpr ⟨h1, hle.trans h2⟩, abs_le.mpr ⟨h1.trans hle, h2⟩⟩
  have hsq : Bounded (sq y) (2 * (1 * 1) + 1) := bmul (abs_bounded hb) (abs_bounded hb) (by norm_num)
  have h1b : Bounded (point 1.0) 1 := by
    have := point_bounded one_value.1
    rwa [one_value.2, abs_one] at this
  have hs0 := bsub h1b hsq (by norm_num)
  obtain ⟨g1, g2, ⟨w₁, m1, d1⟩, ⟨w₂, m2, d2⟩⟩ := sq_facts hy' hsq.1
  have hmag : mag y ≤ 1 := max_le (abs_le.mpr ⟨h1, hle.trans h2⟩) (abs_le.mpr ⟨h1.trans hle, h2⟩)
  have hm2 : mag y ^ 2 ≤ 1 := by
    have : 0 ≤ mag y := (abs_nonneg _).trans (le_max_left _ _)
    nlinarith
  have e : mag y ^ 2 / 2 ^ 51 + 1 / 2 ^ 1073 ≤ 1 / 2 ^ 51 + 1 / 2 ^ 1073 := by
    have := div_le_div_of_nonneg_right hm2 (show (0 : ℝ) ≤ 2 ^ 51 by norm_num)
    linarith
  have nX : Near (sq y) (w₁ ^ 2) (w₂ ^ 2) (1 / 2 ^ 51 + 1 / 2 ^ 1073) :=
    ⟨g1, g2, d1.trans e, d2.trans e⟩
  have b1 : w₁ ^ 2 ≤ 1 := by nlinarith [m1.1, m1.2]
  have b2 : w₂ ^ 2 ≤ 1 := by nlinarith [m2.1, m2.2]
  have p1 := sq_nonneg w₁
  have p2 := sq_nonneg w₂
  have nS := sub_near point_one_near nX (P := 1) (by
    simp only [max_le_iff, abs_le]; constructor <;> constructor <;> linarith) hs0.1
  obtain ⟨fS1, fS2, dS1, dS2⟩ := nS
  have tot : (0 : ℝ) + (1 / 2 ^ 51 + 1 / 2 ^ 1073) + (1 + 0 + (1 / 2 ^ 51 + 1 / 2 ^ 1073)) / 2 ^ 51 +
      1 / 2 ^ 1074 ≤ 1 / 2 ^ 49 := by norm_num
  have wS : Wit (sub (point 1.0) (sq y)) slopeOf (lo y) (hi y) (1 / 2 ^ 49) := by
    refine ⟨hs0.1, fS1, fS2, ⟨w₂, m2, ?_⟩, ⟨w₁, m1, ?_⟩⟩
    · unfold slopeOf; linarith [(abs_le.mp dS1).1]
    · unfold slopeOf; linarith [(abs_le.mp dS2).2]
  have ht : tanhSlope y = clamp (sub (point 1.0) (sq y)) 0.0 1.0 := rfl
  obtain ⟨sC, -, -, vl, vh⟩ := clamp_ends hs0.1 fS1 fS2 zero_lit_value.1 one_value.1
  rw [zero_lit_value.2] at vl
  rw [one_value.2] at vh
  have sound : ∀ t ∈ Set.Icc (lo y) (hi y),
      lo (tanhSlope y) ≤ slopeOf t ∧ slopeOf t ≤ hi (tanhSlope y) := fun t ht' => by
    have ht1 : |t| ≤ 1 := abs_le.mpr ⟨h1.trans ht'.1, ht'.2.trans h2⟩
    have hc := encloses_tanhSlope (y := y) (t := t) (fun _ => ⟨sy, fyl, fyh, ht'.1, ht'.2⟩) ht1
      (by rw [ht]; exact sC)
    obtain ⟨-, -, -, c1, c2⟩ := hc
    have e : slopeOf t = 1 - t * t := by unfold slopeOf; ring
    rw [e]
    exact ⟨c1, c2⟩
  rw [ht] at sound ⊢
  rw [vl, vh]
  rw [vl, vh] at sound
  exact ⟨sC, le_max_right _ _, min_le_right _ _, sound, wS.clamp zero_lit_value.1 one_value.1⟩

/-- The facts of `sharpCurv` on an accepted interval within `[-1, 1]`. -/
theorem sharpCurv_facts {y : Interval} (hy : Proper y) (h1 : -1 ≤ lo y) (h2 : hi y ≤ 1) :
    (∀ t ∈ Set.Icc (lo y) (hi y), lo (sharpCurv y) ≤ curvOf t ∧ curvOf t ≤ hi (sharpCurv y)) ∧
      Wit (sharpCurv y) curvOf (lo y) (hi y) (1 / 2 ^ 46) := by
  obtain ⟨sy, fyl, fyh, hle⟩ := hy
  have al : |value y.lo.toBits| ≤ 1 := abs_le.mpr ⟨h1, hle.trans h2⟩
  have ah : |value y.hi.toBits| ≤ 1 := abs_le.mpr ⟨h1.trans hle, h2⟩
  obtain ⟨bcl, bch, bcd, bpl, bph, bpd⟩ := brackets
  have sA := curvAt_accepted fyl al
  have sB := curvAt_accepted fyh ah
  obtain ⟨-, fA1, fA2, lA, uA⟩ := curvAt_contains fyl sA
  obtain ⟨-, fB1, fB2, lB, uB⟩ := curvAt_contains fyh sB
  have wA : Wit (curvAt y.lo) curvOf (lo y) (hi y) (1 / 2 ^ 46) :=
    Wit.of_near sA (curvAt_near fyl al) ⟨le_rfl, hle⟩
  have wB : Wit (curvAt y.hi) curvOf (lo y) (hi y) (1 / 2 ^ 46) :=
    Wit.of_near sB (curvAt_near fyh ah) ⟨hle, le_rfl⟩
  obtain ⟨-, -, -, vEl, vEh⟩ := hull2_ends sA fA1 fA2 sB fB1 fB2
  set E := hull2 (curvAt y.lo) (curvAt y.hi) with hE
  have wE := wA.hull wB
  have hδ : (0 : ℝ) ≤ 1 / 2 ^ 53 := by norm_num
  have crit1 := crit_le_one
  have critp := crit_pos
  obtain ⟨n1, v1⟩ := neg_value peakHi_value.1
  obtain ⟨n2, v2⟩ := neg_value peakLo_value.1
  -- the critical value `-peak` at `crit`
  have wP1 : (y.lo ≤ critHi && critLo ≤ y.hi) = true →
      Wit ⟨0, -peakHi, -peakLo⟩ curvOf (lo y) (hi y) (1 / 2 ^ 46) := fun hc => by
    have hc' := (crit_test fyl fyh).mp hc
    obtain ⟨t, ht, dt⟩ := near_crit hδ hle (x := crit) (by linarith) (by linarith)
    have ht1 : |t| ≤ 1 := abs_le.mpr ⟨h1.trans ht.1, ht.2.trans h2⟩
    have hL := curvOf_lipschitz (s := crit) ht1 (abs_le.mpr ⟨by linarith, crit1⟩)
    rw [curvOf_crit, abs_le] at hL
    have h5 : (5 : ℝ) / 2 ^ 53 ≤ 1 / 2 ^ 46 := by norm_num
    refine ⟨rfl, n1, n2, ⟨t, ht, ?_⟩, ⟨t, ht, ?_⟩⟩
    · show curvOf t - 1 / 2 ^ 46 ≤ value (-peakHi).toBits
      rw [v1]; linarith [hL.2]
    · show value (-peakLo).toBits ≤ curvOf t + 1 / 2 ^ 46
      rw [v2]; linarith [hL.1]
  obtain ⟨wE1, lE1, uE1, pE1⟩ := maybe_hull wE wP1
  set E1 := if (y.lo ≤ critHi && critLo ≤ y.hi) = true then hull2 E ⟨0, -peakHi, -peakLo⟩ else E
    with hE1
  -- the critical value `peak` at `-crit`
  have wP2 : (y.lo ≤ -critLo && -critHi ≤ y.hi) = true →
      Wit ⟨0, peakLo, peakHi⟩ curvOf (lo y) (hi y) (1 / 2 ^ 46) := fun hc => by
    have hc' := (neg_crit_test fyl fyh).mp hc
    obtain ⟨t, ht, dt⟩ := near_crit hδ hle (x := -crit) (by linarith) (by linarith)
    have ht1 : |t| ≤ 1 := abs_le.mpr ⟨h1.trans ht.1, ht.2.trans h2⟩
    have hL := curvOf_lipschitz (s := -crit) ht1 (abs_le.mpr ⟨by linarith, by linarith⟩)
    rw [curvOf_neg, curvOf_crit, neg_neg, abs_le] at hL
    have h5 : (5 : ℝ) / 2 ^ 53 ≤ 1 / 2 ^ 46 := by norm_num
    refine ⟨rfl, peakLo_value.1, peakHi_value.1, ⟨t, ht, ?_⟩, ⟨t, ht, ?_⟩⟩
    · show curvOf t - 1 / 2 ^ 46 ≤ value peakLo.toBits
      linarith [hL.2]
    · show value peakHi.toBits ≤ curvOf t + 1 / 2 ^ 46
      linarith [hL.1]
  obtain ⟨wQ, lQ, uQ, pQ⟩ := maybe_hull wE1 wP2
  have hq : sharpCurv y = if (y.lo ≤ -critLo && -critHi ≤ y.hi) = true then
      hull2 E1 ⟨0, peakLo, peakHi⟩ else E1 := by
    unfold sharpCurv; rw [ite_eq_left (by simp [sy])]
  rw [hq]
  refine ⟨fun t ht => ⟨?_, ?_⟩, wQ⟩
  · have ht1 : -1 ≤ t := h1.trans ht.1
    refine lQ.trans ?_
    by_cases hc : (y.lo ≤ critHi && critLo ≤ y.hi) = true
    · refine (pE1 hc).1.trans ?_
      show value (-peakHi).toBits ≤ curvOf t
      rw [v1]
      linarith [curvOf_ge_neg_peak ht1]
    · have hc' : hi y < crit ∨ crit < lo y := by
        by_contra hn
        push Not at hn
        exact hc ((crit_test fyl fyh).mpr ⟨by linarith [hn.2], by linarith [hn.1]⟩)
      refine lE1.trans ?_
      rw [vEl]
      exact (min_le_min lA lB).trans (curvOf_ge_min (h1) ht.1 ht.2 hc')
  · have ht1 : t ≤ 1 := ht.2.trans h2
    by_cases hc : (y.lo ≤ -critLo && -critHi ≤ y.hi) = true
    · refine le_trans ?_ (pQ hc).2
      show curvOf t ≤ value peakHi.toBits
      linarith [curvOf_le_peak ht1]
    · have hc' : hi y < -crit ∨ -crit < lo y := by
        by_contra hn
        push Not at hn
        exact hc ((neg_crit_test fyl fyh).mpr ⟨by linarith [hn.2], by linarith [hn.1]⟩)
      refine le_trans ?_ uQ
      refine le_trans ?_ uE1
      rw [vEh]
      exact (curvOf_le_max h2 ht.1 ht.2 hc').trans (max_le_max uA uB)

end Library.Numerics.Interval.Jets
