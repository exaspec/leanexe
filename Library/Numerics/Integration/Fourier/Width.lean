module

public import Library.Numerics.Integration.Fourier.Accept
public import Library.Numerics.LinearAlgebra.Interval.Contraction.ComplexAccept

@[expose] public section

/-!
The widths of the Fourier coefficients' intervals.  `wd X` is the width of an interval and `mg X`
the larger magnitude of its ends.  The width of each operation that the program performs is
bounded by the widths and magnitudes of its operands plus its rounding: `mul_width` from the
quadrature contractions' `mul_near` and the width of the exact range of a product,
`div_point_width` from the division's rounding bound, and `cosI_width` and `sinI_width` from the
form of the Lipschitz enclosure, whose width is the operand's width plus the outward steps
around the value at the midpoint.  The chain of these bounds over the frequency, the phases of the
cells, their sinusoids, the products with the cells' intervals of `z`, the panel integrator's panel
sum, and the final quotient gives `modeCoeff_width`.
-/

namespace Library.Numerics.Integration.Fourier

open Library.Numerics.Bounds Library.Numerics.Interval Library.Numerics.Float64
open Library.Numerics.Integration Library.Numerics.LinearAlgebra.Interval
open Library.Numerics.LinearAlgebra.Interval.Contraction
open Library.Numerics.Polynomial Library.Numerics.Polynomial.Rounding
open LeanExe.ProofKit LeanExe.ProofKit.F64Adjacent
open CodeLib.IEEE64 (value Finite)
open MeasureTheory

set_option exponentiation.threshold 4096

/-- The width of an interval. -/
noncomputable abbrev wd (X : Interval) : ℝ := value X.hi.toBits - value X.lo.toBits

/-- The larger magnitude of an interval's ends. -/
noncomputable abbrev mg (X : Interval) : ℝ := max |value X.lo.toBits| |value X.hi.toBits|

/-! ### Products -/

theorem corner_diff {a b c d x1 x2 y1 y2 : ℝ} (hx1 : x1 = a ∨ x1 = b) (hx2 : x2 = a ∨ x2 = b)
    (hy1 : y1 = c ∨ y1 = d) (hy2 : y2 = c ∨ y2 = d) :
    x1 * y1 - x2 * y2 ≤ max |a| |b| * |d - c| + |b - a| * max |c| |d| := by
  have e : x1 * y1 - x2 * y2 = x1 * (y1 - y2) + y2 * (x1 - x2) := by ring
  have m1 : |x1| ≤ max |a| |b| := by rcases hx1 with rfl | rfl <;> simp
  have m2 : |y2| ≤ max |c| |d| := by rcases hy2 with rfl | rfl <;> simp
  have d1 : |y1 - y2| ≤ |d - c| := by
    rcases hy1 with rfl | rfl <;> rcases hy2 with rfl | rfl <;> simp [abs_sub_comm]
  have d2 : |x1 - x2| ≤ |b - a| := by
    rcases hx1 with rfl | rfl <;> rcases hx2 with rfl | rfl <;> simp [abs_sub_comm]
  rw [e]
  calc x1 * (y1 - y2) + y2 * (x1 - x2) ≤ |x1 * (y1 - y2)| + |y2 * (x1 - x2)| :=
        add_le_add (le_abs_self _) (le_abs_self _)
    _ = |x1| * |y1 - y2| + |y2| * |x1 - x2| := by rw [abs_mul, abs_mul]
    _ ≤ max |a| |b| * |d - c| + |b - a| * max |c| |d| := by
        have := mul_le_mul m1 d1 (abs_nonneg _) ((abs_nonneg _).trans m1)
        have := mul_le_mul m2 d2 (abs_nonneg _) ((abs_nonneg _).trans m2)
        nlinarith

theorem prodHigh_corner (a b c d : ℝ) :
    ∃ x y, (x = a ∨ x = b) ∧ (y = c ∨ y = d) ∧ prodHigh a b c d = x * y := by
  unfold prodHigh
  rcases max_choice (max (a * c) (a * d)) (max (b * c) (b * d)) with h | h <;> rw [h]
  · rcases max_choice (a * c) (a * d) with h' | h' <;> rw [h']
    · exact ⟨a, c, .inl rfl, .inl rfl, rfl⟩
    · exact ⟨a, d, .inl rfl, .inr rfl, rfl⟩
  · rcases max_choice (b * c) (b * d) with h' | h' <;> rw [h']
    · exact ⟨b, c, .inr rfl, .inl rfl, rfl⟩
    · exact ⟨b, d, .inr rfl, .inr rfl, rfl⟩

theorem prodLow_corner (a b c d : ℝ) :
    ∃ x y, (x = a ∨ x = b) ∧ (y = c ∨ y = d) ∧ prodLow a b c d = x * y := by
  unfold prodLow
  rcases min_choice (min (a * c) (a * d)) (min (b * c) (b * d)) with h | h <;> rw [h]
  · rcases min_choice (a * c) (a * d) with h' | h' <;> rw [h']
    · exact ⟨a, c, .inl rfl, .inl rfl, rfl⟩
    · exact ⟨a, d, .inl rfl, .inr rfl, rfl⟩
  · rcases min_choice (b * c) (b * d) with h' | h' <;> rw [h']
    · exact ⟨b, c, .inr rfl, .inl rfl, rfl⟩
    · exact ⟨b, d, .inr rfl, .inr rfl, rfl⟩

/-- The exact range of a product is at most `max|X| |wd Y| + |wd X| max|Y|` wide. -/
theorem prod_width (a b c d : ℝ) :
    prodHigh a b c d - prodLow a b c d ≤ max |a| |b| * |d - c| + |b - a| * max |c| |d| := by
  obtain ⟨x1, y1, hx1, hy1, e1⟩ := prodHigh_corner a b c d
  obtain ⟨x2, y2, hx2, hy2, e2⟩ := prodLow_corner a b c d
  rw [e1, e2]
  exact corner_diff hx1 hx2 hy1 hy2

theorem prod_abs_le {a b c d x y : ℝ} (hx : x = a ∨ x = b) (hy : y = c ∨ y = d) :
    |x * y| ≤ max |a| |b| * max |c| |d| := by
  rw [abs_mul]
  exact mul_le_mul (by rcases hx with rfl | rfl <;> simp) (by rcases hy with rfl | rfl <;> simp)
    (abs_nonneg _) ((abs_nonneg _).trans (le_max_left _ _))

/-- **The width of a product.**  An accepted product is at most
`mg X |wd Y| + |wd X| mg Y + 2 (mg X mg Y 2^-51 + 2^-1073)` wide and at most
`mg X mg Y (1 + 2^-51) + 2^-1073` in magnitude. -/
theorem mul_width {X Y : Interval} (h : (mul X Y).status = 0) :
    wd (mul X Y) ≤ mg X * |wd Y| + |wd X| * mg Y + 2 * (mg X * mg Y / 2 ^ 51 + 1 / 2 ^ 1073) ∧
      mg (mul X Y) ≤ mg X * mg Y * (1 + 1 / 2 ^ 51) + 1 / 2 ^ 1073 := by
  obtain ⟨n1, n2⟩ := mul_near h
  have pw := prod_width (value X.lo.toBits) (value X.hi.toBits) (value Y.lo.toBits)
    (value Y.hi.toBits)
  have l1 := abs_le.mp n1
  have l2 := abs_le.mp n2
  have hm : mag2 X Y = mg X * mg Y := rfl
  rw [hm] at l1 l2
  refine ⟨by simp only [wd]; linarith, ?_⟩
  obtain ⟨x1, y1, hx1, hy1, e1⟩ := prodHigh_corner (value X.lo.toBits) (value X.hi.toBits)
    (value Y.lo.toBits) (value Y.hi.toBits)
  obtain ⟨x2, y2, hx2, hy2, e2⟩ := prodLow_corner (value X.lo.toBits) (value X.hi.toBits)
    (value Y.lo.toBits) (value Y.hi.toBits)
  have p1 := prod_abs_le hx1 hy1
  have p2 := prod_abs_le hx2 hy2
  rw [← e1] at p1
  rw [← e2] at p2
  have := abs_le.mp p1
  have := abs_le.mp p2
  refine max_le (abs_le.mpr ⟨by nlinarith, by nlinarith⟩) (abs_le.mpr ⟨by nlinarith, by nlinarith⟩)

/-! ### Quotients by a point -/

theorem neighbor_dist (up : Bool) {w : UInt64} (hw : Finite w) :
    |value (F64Outward.neighbor up w) - value w| ≤ |value w| / 2 ^ 52 + 1 / 2 ^ 1074 := by
  cases up
  · exact nextDown_dist hw
  · exact nextUp_dist hw

/-- A rounded quotient by `L > 0`, moved one step, lies within `q 2^-51 + 2^-1073` of the exact
quotient when the exact quotient is at most `q ≤ 2^1000` in magnitude. -/
theorem div_corner_near (up : Bool) {p L : Float} {q : ℝ} (fp : Finite p.toBits)
    (hL : Finite L.toBits) (hp : 0 < value L.toBits)
    (hq : |value p.toBits / value L.toBits| ≤ q) (hq2 : q ≤ 2 ^ 1000) :
    |value (F64Outward.neighbor up (Wasm.IEEE64.div p.toBits L.toBits)) -
        value p.toBits / value L.toBits| ≤ q / 2 ^ 51 + 1 / 2 ^ 1073 := by
  have hb0 := scaledMagnitude_ne_zero hp
  have hT : |value p.toBits / value L.toBits| < 2 ^ 1022 := by
    linarith [show (2 : ℝ) ^ 1000 < 2 ^ 1022 by norm_num]
  obtain ⟨fm, em⟩ := F64DivBounds.div_real_mixed _ _ fp hL hb0 hT
  have hn := neighbor_dist up fm
  have hu : CodeLib.IEEE64.unitRoundoff64 = 1 / 2 ^ 53 := u_eq
  have hη : CodeLib.IEEE64.multiplicationUnderflowEpsilon = 1 / 2 ^ 1075 := η_eq
  rw [hu, hη] at em
  have hw : |value (Wasm.IEEE64.div p.toBits L.toBits)| ≤
      q * (1 + 1 / 2 ^ 53) + 1 / 2 ^ 1075 := by
    have := abs_sub_abs_le_abs_sub (value (Wasm.IEEE64.div p.toBits L.toBits))
      (value p.toBits / value L.toBits)
    nlinarith [abs_nonneg (value p.toBits / value L.toBits)]
  have t := abs_sub_le (value (F64Outward.neighbor up (Wasm.IEEE64.div p.toBits L.toBits)))
    (value (Wasm.IEEE64.div p.toBits L.toBits)) (value p.toBits / value L.toBits)
  have q0 : 0 ≤ q := (abs_nonneg _).trans hq
  nlinarith

/-- **The width of a quotient by a point.**  For `A` bounded by `W` and `0 < L` with
`W/L ≤ 2^800`, the quotient by the point `L` is accepted, at most
`|wd A|/L + 2 (W/L 2^-51 + 2^-1073)` wide, and at most `W/L (1 + 2^-51) + 2^-1073` in magnitude. -/
theorem div_point_width {A : Interval} {W : ℝ} {L : Float} (hA : Bounded A W)
    (hL : Finite L.toBits) (hp : 0 < value L.toBits) (h : W / value L.toBits ≤ 2 ^ 800) :
    (div A (point L)).status = 0 ∧
      wd (div A (point L)) ≤ |wd A| / value L.toBits +
        2 * (W / value L.toBits / 2 ^ 51 + 1 / 2 ^ 1073) ∧
      mg (div A (point L)) ≤ W / value L.toBits * (1 + 1 / 2 ^ 51) + 1 / 2 ^ 1073 := by
  have hu : u = 1 / 2 ^ 53 := u_eq
  have hη : η = 1 / 2 ^ 1075 := η_eq
  have hW : 0 ≤ W := (abs_nonneg _).trans hA.2.2.2.1
  have hWL : 0 ≤ W / value L.toBits := div_nonneg hW hp.le
  have hs := (div_point_bounded hA hL hp (by rw [hu, hη]; nlinarith)).1
  obtain ⟨sA, fAl, fAh, bAl, bAh⟩ := hA
  have hlt : (0 : Float) < L := (lt_iff_value zero_value.1 hL).mpr (by rw [zero_value.2]; exact hp)
  have e : div A (point L) = divCore A ⟨0, L, L⟩ := by
    rw [point_eq_of hL]
    simp only [div, hlt, ite_true]
  have hq : ∀ p : Float, |value p.toBits| ≤ W →
      |value p.toBits / value L.toBits| ≤ W / value L.toBits := fun p bp => by
    rw [abs_div, abs_of_pos hp]
    exact div_le_div_of_nonneg_right bp hp.le
  have c := fun (up : Bool) (p : Float) (fp : Finite p.toBits) (bp : |value p.toBits| ≤ W) =>
    div_corner_near up fp hL hp (hq p bp) (h.trans (by norm_num))
  have l1 := abs_le.mp (c false A.lo fAl bAl)
  have l2 := abs_le.mp (c false A.hi fAh bAh)
  have u1 := abs_le.mp (c true A.lo fAl bAl)
  have u2 := abs_le.mp (c true A.hi fAh bAh)
  have q1 := abs_le.mp (hq A.lo bAl)
  have q2 := abs_le.mp (hq A.hi bAh)
  rw [e] at hs ⊢
  have hs' := hs
  unfold divCore at hs'
  obtain ⟨-, hl, hh⟩ := (join_status _ _ _).mp hs'
  obtain ⟨el, eh⟩ := join_fields hs'
  obtain ⟨-, vl, -⟩ := divEnd_lower hl
  obtain ⟨-, vh, -⟩ := divEnd_upper hh
  have lo_eq : value (divCore A ⟨0, L, L⟩).lo.toBits =
      min (value (F64Outward.neighbor false (Wasm.IEEE64.div A.lo.toBits L.toBits)))
        (value (F64Outward.neighbor false (Wasm.IEEE64.div A.hi.toBits L.toBits))) := by
    unfold divCore; rw [el, vl]; simp only [min_self]; rfl
  have hi_eq : value (divCore A ⟨0, L, L⟩).hi.toBits =
      max (value (F64Outward.neighbor true (Wasm.IEEE64.div A.lo.toBits L.toBits)))
        (value (F64Outward.neighbor true (Wasm.IEEE64.div A.hi.toBits L.toBits))) := by
    unfold divCore; rw [eh, vh]; simp only [max_self]; rfl
  have hd : |value A.hi.toBits / value L.toBits - value A.lo.toBits / value L.toBits| =
      |wd A| / value L.toBits := by
    rw [← sub_div, abs_div, abs_of_pos hp]
  have hd' := abs_le.mp (le_of_eq hd)
  refine ⟨hs, ?_, ?_⟩
  · simp only [wd]
    rw [lo_eq, hi_eq]
    have m1 : min (value (F64Outward.neighbor false (Wasm.IEEE64.div A.lo.toBits L.toBits)))
        (value (F64Outward.neighbor false (Wasm.IEEE64.div A.hi.toBits L.toBits))) ≥
        min (value A.lo.toBits / value L.toBits) (value A.hi.toBits / value L.toBits) -
          (W / value L.toBits / 2 ^ 51 + 1 / 2 ^ 1073) := by
      rcases le_total (value A.lo.toBits / value L.toBits) (value A.hi.toBits / value L.toBits)
        with hc | hc
      · rw [min_eq_left hc]; exact le_min (by linarith) (by linarith)
      · rw [min_eq_right hc]; exact le_min (by linarith) (by linarith)
    have m2 : max (value (F64Outward.neighbor true (Wasm.IEEE64.div A.lo.toBits L.toBits)))
        (value (F64Outward.neighbor true (Wasm.IEEE64.div A.hi.toBits L.toBits))) ≤
        max (value A.lo.toBits / value L.toBits) (value A.hi.toBits / value L.toBits) +
          (W / value L.toBits / 2 ^ 51 + 1 / 2 ^ 1073) := by
      rcases le_total (value A.lo.toBits / value L.toBits) (value A.hi.toBits / value L.toBits)
        with hc | hc
      · rw [max_eq_right hc]; exact max_le (by linarith) (by linarith)
      · rw [max_eq_left hc]; exact max_le (by linarith) (by linarith)
    have m3 : max (value A.lo.toBits / value L.toBits) (value A.hi.toBits / value L.toBits) -
        min (value A.lo.toBits / value L.toBits) (value A.hi.toBits / value L.toBits) ≤
          |wd A| / value L.toBits := by
      rcases le_total (value A.lo.toBits / value L.toBits) (value A.hi.toBits / value L.toBits)
        with hc | hc
      · rw [max_eq_right hc, min_eq_left hc]; linarith
      · rw [max_eq_left hc, min_eq_right hc]; linarith
    linarith
  · simp only [mg]
    rw [lo_eq, hi_eq]
    refine max_le (abs_le.mpr ⟨?_, ?_⟩) (abs_le.mpr ⟨?_, ?_⟩)
    · exact le_min (by nlinarith) (by nlinarith)
    · exact (min_le_left _ _).trans (by nlinarith)
    · exact (le_max_left _ _).trans' (by nlinarith)
    · exact max_le (by nlinarith) (by nlinarith)

/-! ### Sine and cosine -/

/-- `outward2` of a word within one step of a number of magnitude at most 1 lies within `2^-49` of
the word. -/
theorem outward2_dist (up : Bool) {w : Float} {y : ℝ}
    (hw : LeanExe.ProofKit.F64SignedRounding.WithinSteps 1 y w.toBits) (hy : |y| ≤ 1) :
    |value (outward2 up w).value.toBits - value w.toBits| ≤ 1 / 2 ^ 49 := by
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
  have ev : (outward2 up w).value.toBits =
      F64Outward.neighbor up (F64Outward.neighbor up w.toBits) := by
    rw [eo, v2, v1]
  have c1 := neighbor_bound up f0 b0 (by norm_num)
  have d1 := neighbor_dist up f0
  have d2 := neighbor_dist up c1.1
  rw [ev]
  have := abs_sub_le (value (F64Outward.neighbor up (F64Outward.neighbor up w.toBits)))
    (value (F64Outward.neighbor up w.toBits)) (value w.toBits)
  have := c1.2
  nlinarith [abs_nonneg (value w.toBits)]

/-- The midpoint of an interval with ends at most `T ≤ 2^1000` lies within `T 2^-50 + 2^-1073` of
the exact midpoint. -/
theorem mid_near {a : Interval} {T : ℝ} (hlo : Finite a.lo.toBits) (hhi : Finite a.hi.toBits)
    (bl : |value a.lo.toBits| ≤ T) (bh : |value a.hi.toBits| ≤ T) (hT : T ≤ 2 ^ 1000) :
    |value (mid a).toBits - (value a.lo.toBits + value a.hi.toBits) / 2| ≤
      T / 2 ^ 50 + 1 / 2 ^ 1073 := by
  obtain ⟨fh, vh⟩ := half_value
  have hu : u = 1 / 2 ^ 53 := u_eq
  have hη : η = 1 / 2 ^ 1075 := η_eq
  have hT0 : 0 ≤ T := (abs_nonneg _).trans bl
  have fd : Finite (a.hi - a.lo).toBits := fsub_finite hhi hlo (by
    simp only [v]
    have := abs_sub (value a.hi.toBits) (value a.lo.toBits)
    linarith [show (2 : ℝ) ^ 1000 + 2 ^ 1000 < 2 ^ 1024 - 2 ^ 970 by norm_num])
  have ed := fsub_rel hhi hlo fd
  simp only [v] at ed
  have hdiff := abs_sub (value a.hi.toBits) (value a.lo.toBits)
  have bd : |value (a.hi - a.lo).toBits| ≤ 2 * T * (1 + u) := by
    have := abs_sub_abs_le_abs_sub (value (a.hi - a.lo).toBits)
      (value a.hi.toBits - value a.lo.toBits)
    have := mul_le_mul_of_nonneg_left hdiff u_nonneg
    nlinarith
  have fp : Finite ((a.hi - a.lo) * 0.5).toBits := fmul_finite fd fh (by
    simp only [v]; rw [vh, abs_mul]; rw [hu] at bd; norm_num
    nlinarith)
  have ep := fmul_rel fd fh fp
  simp only [v] at ep
  rw [vh] at ep
  have bp : |value ((a.hi - a.lo) * 0.5).toBits| ≤ T * (1 + u) * (1 + u) + η := by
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
  have es := fadd_rel hlo fp fs
  simp only [v] at es
  show |value (a.lo + (a.hi - a.lo) * 0.5).toBits - (value a.lo.toBits + value a.hi.toBits) / 2| ≤ _
  have e3 : value (a.lo + (a.hi - a.lo) * 0.5).toBits -
      (value a.lo.toBits + value a.hi.toBits) / 2 =
      (value (a.lo + (a.hi - a.lo) * 0.5).toBits -
        (value a.lo.toBits + value ((a.hi - a.lo) * 0.5).toBits)) +
      (value ((a.hi - a.lo) * 0.5).toBits - value (a.hi - a.lo).toBits * (1 / 2)) +
      (value (a.hi - a.lo).toBits - (value a.hi.toBits - value a.lo.toBits)) / 2 := by ring
  rw [e3]
  have t1 := abs_add_three (value (a.lo + (a.hi - a.lo) * 0.5).toBits -
        (value a.lo.toBits + value ((a.hi - a.lo) * 0.5).toBits))
      (value ((a.hi - a.lo) * 0.5).toBits - value (a.hi - a.lo).toBits * (1 / 2))
      ((value (a.hi - a.lo).toBits - (value a.hi.toBits - value a.lo.toBits)) / 2)
  have t2 : |(value (a.hi - a.lo).toBits - (value a.hi.toBits - value a.lo.toBits)) / 2| ≤
      u * (2 * T) / 2 := by
    rw [abs_div, show |(2 : ℝ)| = 2 by norm_num]
    have := mul_le_mul_of_nonneg_left hdiff u_nonneg
    have := mul_le_mul_of_nonneg_left (add_le_add bh bl) u_nonneg
    linarith
  have t3 := abs_add_le (value a.lo.toBits) (value ((a.hi - a.lo) * 0.5).toBits)
  have t4 : |value (a.hi - a.lo).toBits * (1 / 2)| ≤ T * (1 + u) := by
    rw [abs_mul, show |(1 : ℝ) / 2| = 1 / 2 by norm_num]; linarith
  have t5 := mul_le_mul_of_nonneg_left t3 u_nonneg
  have t6 := mul_le_mul_of_nonneg_left t4 u_nonneg
  rw [hu, hη] at *
  nlinarith

/-- The arithmetic of the width of a Lipschitz enclosure. -/
theorem lip_arith {w T em h l r : ℝ} (hT : 0 ≤ T) (hem : em ≤ T / 2 ^ 50 + 1 / 2 ^ 1073)
    (hhl : h - l ≤ 1 / 2 ^ 48) (hh : |h| ≤ 2) (hl : |l| ≤ 2)
    (hr : |r| ≤ (|w| / 2 + em) * (1 + 1 / 2 ^ 51) + 1 / 2 ^ 1074) :
    (h - l) + 2 * r + (|h| + |l| + 2 * |r|) / 2 ^ 51 + 1 / 2 ^ 1073 ≤
      |w| * (1 + 1 / 2 ^ 49) + T / 2 ^ 48 + 1 / 2 ^ 47 := by
  have r1 := le_abs_self r
  have w0 := abs_nonneg w
  have hA : 2 * |r| ≤ (|w| + 2 * em) * (1 + 1 / 2 ^ 51) + 2 / 2 ^ 1074 := by linarith
  have hB := mul_le_mul_of_nonneg_right hA (show (0 : ℝ) ≤ 1 + 1 / 2 ^ 51 by norm_num)
  have hE := mul_le_mul_of_nonneg_right hem
    (show (0 : ℝ) ≤ 2 * (1 + 1 / 2 ^ 51) * (1 + 1 / 2 ^ 51) by norm_num)
  have hW := mul_le_mul_of_nonneg_left (show (1 + 1 / 2 ^ 51 : ℝ) * (1 + 1 / 2 ^ 51) ≤
    1 + 1 / 2 ^ 49 by norm_num) w0
  nlinarith

/-- **The width of a Lipschitz enclosure.**  For `a` bounded by `T ≤ 2^800` and a value within one
step of a number of magnitude at most 1, `lipschitz a (mid a) fm` is at most
`|wd a| (1 + 2^-49) + T 2^-48 + 2^-47` wide. -/
theorem lipschitz_width {a : Interval} {T : ℝ} (ha : Bounded a T) (hT : T ≤ 2 ^ 800) {y : ℝ}
    (hy : |y| ≤ 1) {fm : Float}
    (hw : LeanExe.ProofKit.F64SignedRounding.WithinSteps 1 y fm.toBits) :
    wd (lipschitz a (mid a) fm) ≤ |wd a| * (1 + 1 / 2 ^ 49) + T / 2 ^ 48 + 1 / 2 ^ 47 := by
  obtain ⟨sa, fl, fh, bl, bh⟩ := ha
  have hT0 : 0 ≤ T := (abs_nonneg _).trans bl
  obtain ⟨fm', bm⟩ := mid_bounded fl fh bl bh (hT.trans (by norm_num))
  have hmn := mid_near fl fh bl bh (hT.trans (by norm_num))
  have hu : u = 1 / 2 ^ 53 := u_eq
  have hc : (1 + u) * (T + (3 * T + 1)) < 2 ^ 900 := by rw [hu]; nlinarith
  obtain ⟨u1, uf, ub⟩ := outSub_bounded true fh fm' bh bm hc
  have hc' : (1 + u) * ((3 * T + 1) + T) < 2 ^ 900 := by rw [hu]; nlinarith
  obtain ⟨d1, df, db⟩ := outSub_bounded true fm' fl bm bl hc'
  set R := stepBound T (3 * T + 1) with hR
  have hR' : stepBound (3 * T + 1) T = R := by rw [hR]; simp only [stepBound]; ring
  rw [hR'] at db
  obtain ⟨rf, rv⟩ := fmax_value uf df
  have rb : |value (fmax (outSub true a.hi (mid a)).value
      (outSub true (mid a) a.lo).value).toBits| ≤ R := by
    rw [rv, abs_le]
    rw [abs_le] at ub db
    constructor
    · exact ub.1.trans (le_max_left _ _)
    · exact max_le ub.2 db.2
  have hr : (reach a (mid a)).status = 0 ∧
      (reach a (mid a)).value =
        fmax (outSub true a.hi (mid a)).value (outSub true (mid a) a.lo).value := by
    unfold reach
    simp only [beq_iff_eq.mpr u1, beq_iff_eq.mpr d1, Bool.and_self, ite_true, and_self]
  obtain ⟨l1, lf, lb⟩ := outward2_unit false hw hy
  obtain ⟨h1, hf, hb⟩ := outward2_unit true hw hy
  have ld := outward2_dist false hw hy
  have hd := outward2_dist true hw hy
  have rv' := rv
  rw [← hr.2] at rf rb rv'
  have hRb : R ≤ 2 ^ 803 := by
    rw [hR]; simp only [stepBound]; rw [hu]; nlinarith
  have hcl : (1 + u) * (2 + R) < 2 ^ 900 := by rw [hu]; nlinarith
  obtain ⟨o1, of1, -⟩ := outSub_bounded false lf rf lb rb hcl
  obtain ⟨o2, of2, -⟩ := outAdd_bounded true hf rf hb rb hcl
  have hj : (lipschitz a (mid a) fm) =
      ⟨0, (outSub false (outward2 false fm).value (reach a (mid a)).value).value,
      (outAdd true (outward2 true fm).value (reach a (mid a)).value).value⟩ := by
    unfold lipschitz
    simp only [beq_iff_eq.mpr hr.1, beq_iff_eq.mpr l1, beq_iff_eq.mpr h1, Bool.and_self, ite_true]
    simp [join, sa, o1, o2]
  rw [hj]
  simp only [wd]
  -- the ends against `l - r` and `h + r`
  have n1 := outSub_near o1
  have n2 := outAdd_near o2
  -- the reach against the distances from the midpoint
  have e1 := outSub_near u1
  have e2 := outSub_near d1
  set m := value (mid a).toBits
  set lo := value a.lo.toBits
  set hi := value a.hi.toBits
  set r := value (reach a (mid a)).value.toBits
  have hrv : r = max (value (outSub true a.hi (mid a)).value.toBits)
      (value (outSub true (mid a) a.lo).value.toBits) := rv'
  have k1 : |hi - m| ≤ |hi - lo| / 2 + (T / 2 ^ 50 + 1 / 2 ^ 1073) := by
    have := abs_le.mp hmn
    rw [abs_le]; constructor <;> cases abs_cases (hi - lo) <;> linarith
  have k2 : |m - lo| ≤ |hi - lo| / 2 + (T / 2 ^ 50 + 1 / 2 ^ 1073) := by
    have := abs_le.mp hmn
    rw [abs_le]; constructor <;> cases abs_cases (hi - lo) <;> linarith
  have rabs : |r| ≤ (|hi - lo| / 2 + (T / 2 ^ 50 + 1 / 2 ^ 1073)) * (1 + 1 / 2 ^ 51) +
      1 / 2 ^ 1074 := by
    rw [hrv]
    have a1 := abs_le.mp e1
    have a2 := abs_le.mp e2
    have b1 := abs_le.mp k1
    have b2 := abs_le.mp k2
    have c1 : |hi - m| / 2 ^ 51 ≤ (|hi - lo| / 2 + (T / 2 ^ 50 + 1 / 2 ^ 1073)) / 2 ^ 51 :=
      div_le_div_of_nonneg_right k1 (by norm_num)
    have c2 : |m - lo| / 2 ^ 51 ≤ (|hi - lo| / 2 + (T / 2 ^ 50 + 1 / 2 ^ 1073)) / 2 ^ 51 :=
      div_le_div_of_nonneg_right k2 (by norm_num)
    rw [abs_le]
    constructor
    · exact (le_max_left _ _).trans' (by linarith)
    · exact max_le (by linarith) (by linarith)
  have hhl : value (outward2 true fm).value.toBits - value (outward2 false fm).value.toBits ≤
      1 / 2 ^ 48 := by
    have := abs_le.mp ld
    have := abs_le.mp hd
    linarith
  have key := lip_arith (w := hi - lo) hT0 le_rfl hhl hb lb rabs
  have q1 := abs_le.mp n1
  have q2 := abs_le.mp n2
  have s1 := abs_add_le (value (outward2 true fm).value.toBits) r
  have s2 := abs_sub (value (outward2 false fm).value.toBits) r
  have : |value (outward2 true fm).value.toBits + r| / 2 ^ 51 ≤
      (|value (outward2 true fm).value.toBits| + |r|) / 2 ^ 51 :=
    div_le_div_of_nonneg_right s1 (by norm_num)
  have : |value (outward2 false fm).value.toBits - r| / 2 ^ 51 ≤
      (|value (outward2 false fm).value.toBits| + |r|) / 2 ^ 51 :=
    div_le_div_of_nonneg_right s2 (by norm_num)
  have hw' : |hi - lo| = |wd a| := rfl
  rw [hw'] at key
  linarith

/-- `clamp X (-1) 1` is at most as wide as an accepted `X` with finite ends. -/
theorem clamp_width {X : Interval} (hs : X.status = 0) (fl : Finite X.lo.toBits)
    (fh : Finite X.hi.toBits) : wd (clamp X (-1.0) 1.0) ≤ wd X := by
  obtain ⟨fn, -⟩ := neg_one_value
  obtain ⟨fo, -⟩ := one_value
  have e : clamp X (-1.0) 1.0 = ⟨0, fmax X.lo (-1.0), fmin X.hi 1.0⟩ := by
    unfold clamp
    rw [(Library.Numerics.Interval.finite_iff _).mpr fn,
      (Library.Numerics.Interval.finite_iff _).mpr fo, beq_iff_eq.mpr hs]
    rfl
  rw [e]
  obtain ⟨-, v1⟩ := fmax_value fl fn
  obtain ⟨-, v2⟩ := fmin_value fh fo
  simp only [wd]
  rw [v1, v2]
  linarith [le_max_left (value X.lo.toBits) (value (-1.0 : Float).toBits),
    min_le_left (value X.hi.toBits) (value (1.0 : Float).toBits)]

theorem trig_width {a : Interval} {T : ℝ} (ha : Bounded a T) (hT : T ≤ 2 ^ 800) {y : ℝ}
    (hy : |y| ≤ 1) {fm : Float}
    (hw : LeanExe.ProofKit.F64SignedRounding.WithinSteps 1 y fm.toBits) :
    wd (clamp (lipschitz a (mid a) fm) (-1.0) 1.0) ≤
      |wd a| * (1 + 1 / 2 ^ 49) + T / 2 ^ 48 + 1 / 2 ^ 47 := by
  obtain ⟨s, fl, fh⟩ := lipschitz_accepts ha hT hy hw
  exact (clamp_width s fl fh).trans (lipschitz_width ha hT hy hw)

/-- **The width of the cosine's enclosure.**  For `a` bounded by `T ≤ 2^800`, `cosI a` is at most
`|wd a| (1 + 2^-49) + T 2^-48 + 2^-47` wide. -/
theorem cosI_width {a : Interval} {T : ℝ} (ha : Bounded a T) (hT : T ≤ 2 ^ 800) :
    wd (cosI Trig.invPi Trig.halfPi a) ≤ |wd a| * (1 + 1 / 2 ^ 49) + T / 2 ^ 48 + 1 / 2 ^ 47 := by
  have fm := (mid_bounded ha.2.1 ha.2.2.1 ha.2.2.2.1 ha.2.2.2.2 (hT.trans (by norm_num))).1
  exact trig_width ha hT (Real.abs_cos_le_one _) (Trig.TrigSinCos.cos_within (mid a) fm)

/-- **The width of the sine's enclosure.** -/
theorem sinI_width {a : Interval} {T : ℝ} (ha : Bounded a T) (hT : T ≤ 2 ^ 800) :
    wd (sinI Trig.invPi Trig.halfPi a) ≤ |wd a| * (1 + 1 / 2 ^ 49) + T / 2 ^ 48 + 1 / 2 ^ 47 := by
  have fm := (mid_bounded ha.2.1 ha.2.2.1 ha.2.2.2.1 ha.2.2.2.2 (hT.trans (by norm_num))).1
  exact trig_width ha hT (Real.abs_sin_le_one _) (Trig.TrigSinCos.sin_within (mid a) fm)

/-! ### The frequency and the cells -/

theorem piI_facts : wd piI = 1 / 2 ^ 51 ∧ mg piI ≤ 3.1416 := by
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
  have e1 : value piI.lo.toBits = 7074237752028440 / 2 ^ 51 := by
    show value (Float.ofBits 0x400921FB54442D18).toBits = _; rw [hlo, vlo]
  have e2 : value piI.hi.toBits = 7074237752028441 / 2 ^ 51 := by
    show value (Float.ofBits 0x400921FB54442D19).toBits = _; rw [hhi, vhi]
  refine ⟨by simp only [wd]; rw [e1, e2]; norm_num, ?_⟩
  simp only [mg]; rw [e1, e2]
  refine max_le ?_ ?_ <;> rw [abs_le] <;> constructor <;> norm_num

theorem bounded_of_mg {X : Interval} {B : ℝ} (hs : X.status = 0) (fl : Finite X.lo.toBits)
    (fh : Finite X.hi.toBits) (hm : mg X ≤ B) : Bounded X B :=
  ⟨hs, fl, fh, (le_max_left _ _).trans hm, (le_max_right _ _).trans hm⟩

/-- The interval of `ω = 2πk/L` is at most `|k| 2^-45 / L + 2^-671` wide and at most
`6.3 |k| / L + 2^-672` in magnitude, for `|k| ≤ 2^53` and `L ≥ 2^-400`. -/
theorem frequency_width {L : Float} {k : Int64} (hk : k.toInt.natAbs ≤ 2 ^ 53)
    (hL : Finite L.toBits) (hl : 1 / 2 ^ 400 ≤ value L.toBits) :
    wd (frequency L k) ≤ |(k.toInt : ℝ)| / 2 ^ 45 / value L.toBits + 1 / 2 ^ 671 ∧
      mg (frequency L k) ≤ 6.3 * |(k.toInt : ℝ)| / value L.toBits + 1 / 2 ^ 672 := by
  have hp : 0 < value L.toBits := lt_of_lt_of_le (by positivity) hl
  set κ := |(k.toInt : ℝ)| with hκ
  have κ0 : 0 ≤ κ := abs_nonneg _
  have κ1 : κ ≤ 2 ^ 53 := by rw [hκ, ← Int.cast_abs, Int.abs_eq_natAbs]; exact_mod_cast hk
  have hu : u = 1 / 2 ^ 53 := u_eq
  have hη : η = 1 / 2 ^ 1075 := η_eq
  obtain ⟨p1, p2⟩ := piI_facts
  have b2 : Bounded (point 2.0) 2 := by
    have := point_bounded two_value.1
    rwa [two_value.2, abs_two] at this
  have w2 : wd (point 2.0) = 0 := by simp only [wd]; rw [point_eq_of two_value.1]; ring
  have m2 : mg (point 2.0) = 2 := by
    simp only [mg]; rw [point_eq_of two_value.1]; simp only [two_value.2, max_self, abs_two]
  have sT := (mul_bounded b2 piI_bounded (by rw [hu, hη]; norm_num)).1
  obtain ⟨wT, mT⟩ := mul_width sT
  rw [w2, m2, p1, abs_zero, zero_mul, add_zero] at wT
  rw [m2] at mT
  have wT' : |wd (mul (point 2.0) piI)| ≤ 1 / 2 ^ 47 := by
    have := (mul_sound sT).2.2 _ _ ((point_sound b2.1).2) (encloses_pi piI_bounded.1)
    obtain ⟨-, -, -, l1, l2⟩ := this
    rw [abs_of_nonneg (by simp only [wd]; linarith)]
    have : (2 : ℝ) * (1 / 2 ^ 51) ≥ 0 := by norm_num
    nlinarith
  have mT' : mg (mul (point 2.0) piI) ≤ 6.2833 := by nlinarith
  obtain ⟨kf, kv⟩ := Signed64Value.toFloat_exact k hk
  have bk : Bounded (ofInt k) κ := by
    have := point_bounded kf
    rwa [kv] at this
  have wk : wd (ofInt k) = 0 := by
    unfold ofInt; simp only [wd]; rw [point_eq_of kf]; ring
  have mk : mg (ofInt k) = κ := by
    unfold ofInt; simp only [mg]; rw [point_eq_of kf]; simp only [max_self, kv]; exact hκ.symm
  have bT : Bounded (mul (point 2.0) piI) 6.2833 :=
    bounded_of_mg sT (mul_bounded b2 piI_bounded (by rw [hu, hη]; norm_num)).2.1
      (mul_bounded b2 piI_bounded (by rw [hu, hη]; norm_num)).2.2.1 mT'
  have bU := mul_bounded bT bk (by rw [hu, hη]; nlinarith)
  obtain ⟨wU, mU⟩ := mul_width bU.1
  rw [wk, mk, abs_zero, mul_zero, zero_add] at wU
  have wU' : |wd (mul (mul (point 2.0) piI) (ofInt k))| ≤ κ / 2 ^ 46 + 1 / 2 ^ 1072 := by
    have := (mul_sound bU.1).2.2 _ _ ((mul_sound sT).2.2 _ _ ((point_sound b2.1).2)
      (encloses_pi piI_bounded.1)) ((point_sound bk.1).2)
    obtain ⟨-, -, -, l1, l2⟩ := this
    rw [abs_of_nonneg (by simp only [wd]; linarith)]
    have : |wd (mul (point 2.0) piI)| * κ ≤ 1 / 2 ^ 47 * κ := mul_le_mul_of_nonneg_right wT' κ0
    have : mg (mul (point 2.0) piI) * κ ≤ 6.2833 * κ := mul_le_mul_of_nonneg_right mT' κ0
    nlinarith
  have mU' : mg (mul (mul (point 2.0) piI) (ofInt k)) ≤ 6.29 * κ + 1 / 2 ^ 1073 := by
    have : mg (mul (point 2.0) piI) * κ ≤ 6.2833 * κ := mul_le_mul_of_nonneg_right mT' κ0
    nlinarith
  have bU' := bounded_of_mg bU.1 bU.2.1 bU.2.2.1 mU'
  have hq : (6.29 * κ + 1 / 2 ^ 1073) / value L.toBits ≤ 2 ^ 800 := by
    rw [div_le_iff₀ hp]; nlinarith
  obtain ⟨-, wO, mO⟩ := div_point_width bU' hL hp hq
  unfold frequency
  have iq : 1 / value L.toBits ≤ 2 ^ 400 := by
    rw [div_le_iff₀ hp]; nlinarith
  have iq0 : 0 < 1 / value L.toBits := by positivity
  set q := 1 / value L.toBits with hq'
  have dv : ∀ x : ℝ, x / value L.toBits = x * q := fun x => by rw [hq']; ring
  simp only [dv] at wO mO ⊢
  have t1 := mul_le_mul_of_nonneg_right wU' iq0.le
  constructor
  · have : 1 / 2 ^ 1072 * q ≤ 1 / 2 ^ 1072 * 2 ^ 400 := mul_le_mul_of_nonneg_left iq (by norm_num)
    have : 1 / 2 ^ 1073 * q ≤ 1 / 2 ^ 1073 * 2 ^ 400 := mul_le_mul_of_nonneg_left iq (by norm_num)
    have : 0 ≤ κ * q := mul_nonneg κ0 iq0.le
    linarith
  · have : 1 / 2 ^ 1073 * q ≤ 1 / 2 ^ 1073 * 2 ^ 400 := mul_le_mul_of_nonneg_left iq (by norm_num)
    have : 0 ≤ κ * q := mul_nonneg κ0 iq0.le
    linarith

theorem phase_arith {wF mF h mX ℓ q κ w : ℝ} (hq : q * ℓ = 1) (κ0 : 0 ≤ κ) (q0 : 0 ≤ q)
    (hw : w ≤ mF * h + wF * mX + 2 * (mF * mX / 2 ^ 51 + 1 / 2 ^ 1073))
    (hwF : wF ≤ κ / 2 ^ 45 * q + 1 / 2 ^ 671) (hmF : mF ≤ 6.3 * κ * q + 1 / 2 ^ 672)
    (h0 : 0 ≤ h) (hh : h ≤ ℓ) (mX0 : 0 ≤ mX) (hmX : mX ≤ ℓ) (hℓ : ℓ ≤ 2 ^ 400) :
    w ≤ 6.3 * κ * h * q + κ / 2 ^ 44 + 1 / 2 ^ 270 := by
  have c1 : 0 ≤ κ / 2 ^ 45 * q + 1 / 2 ^ 671 := by positivity
  have c2 : 0 ≤ 6.3 * κ * q + 1 / 2 ^ 672 := by positivity
  have e1 := mul_le_mul_of_nonneg_right hmF h0
  have e2 := mul_le_mul hwF hmX mX0 c1
  have e3 := mul_le_mul hmF hmX mX0 c2
  have e4 : κ * q * ℓ = κ := by rw [mul_assoc, hq, mul_one]
  linarith

/-- The interval of `ωs` on a cell `[x, y]` of `[0, L]` is at most
`6.3 |k| (y - x) / L + |k| 2^-44 + 2^-270` wide and at most `6.31 |k| + 2^-271` in magnitude. -/
theorem phase_width {L : Float} {k : Int64} (hk : k.toInt.natAbs ≤ 2 ^ 53)
    (hL : Finite L.toBits) (hl : 1 / 2 ^ 400 ≤ value L.toBits) (hh : value L.toBits ≤ 2 ^ 400)
    {x y : Float} (fx : Finite x.toBits) (fy : Finite y.toBits) (hx0 : 0 ≤ value x.toBits)
    (hxy : value x.toBits ≤ value y.toBits) (hyL : value y.toBits ≤ value L.toBits) :
    wd (mul (frequency L k) ⟨0, x, y⟩) ≤
        6.3 * |(k.toInt : ℝ)| * (value y.toBits - value x.toBits) * (1 / value L.toBits) +
          |(k.toInt : ℝ)| / 2 ^ 44 + 1 / 2 ^ 270 ∧
      mg (mul (frequency L k) ⟨0, x, y⟩) ≤ 6.31 * |(k.toInt : ℝ)| + 1 / 2 ^ 271 := by
  have hp : 0 < value L.toBits := lt_of_lt_of_le (by positivity) hl
  obtain ⟨bt, -⟩ := phase_bounded hk hL hl hh fx fy hx0 hxy hyL
  obtain ⟨wT, mT⟩ := mul_width bt.1
  obtain ⟨wF, mF⟩ := frequency_width hk hL hl
  have cF := encloses_frequency (L := L) hk (mul_sound bt.1).1
  have wF0 : 0 ≤ wd (frequency L k) := by
    simp only [wd]; linarith [cF.2.2.2.1, cF.2.2.2.2]
  have wX : wd (⟨0, x, y⟩ : Interval) = value y.toBits - value x.toBits := rfl
  have mX : mg (⟨0, x, y⟩ : Interval) ≤ value L.toBits :=
    max_le (by rw [abs_of_nonneg hx0]; linarith) (by rw [abs_of_nonneg (hx0.trans hxy)]; exact hyL)
  have mX0 : 0 ≤ mg (⟨0, x, y⟩ : Interval) := (abs_nonneg _).trans (le_max_left _ _)
  have mF0 : 0 ≤ mg (frequency L k) := (abs_nonneg _).trans (le_max_left _ _)
  rw [abs_of_nonneg wF0, wX, abs_of_nonneg (sub_nonneg.mpr hxy)] at wT
  set κ := |(k.toInt : ℝ)| with hκ
  have κ0 : 0 ≤ κ := abs_nonneg _
  have q0 : 0 ≤ 1 / value L.toBits := (one_div_pos.mpr hp).le
  have hq : 1 / value L.toBits * value L.toBits = 1 := by field_simp
  set q := 1 / value L.toBits with hq'
  have dv : ∀ x : ℝ, x / value L.toBits = x * q := fun x => by rw [hq']; ring
  simp only [dv] at wF mF
  refine ⟨phase_arith hq κ0 q0 wT wF mF (sub_nonneg.mpr hxy) (by linarith) mX0 mX hh, ?_⟩
  have c2 : 0 ≤ 6.3 * κ * q + 1 / 2 ^ 672 := by positivity
  have e3 := mul_le_mul mF mX mX0 c2
  have e4 : κ * q * value L.toBits = κ := by rw [mul_assoc, hq, mul_one]
  have e5 : 0 ≤ mg (frequency L k) * mg (⟨0, x, y⟩ : Interval) := mul_nonneg mF0 mX0
  linarith

theorem sinusoid_arith {wT T wC κ h q : ℝ} (κ0 : 0 ≤ κ) (hq : 0 ≤ h * q) (wT0 : 0 ≤ wT)
    (hwT : wT ≤ 6.3 * κ * h * q + κ / 2 ^ 44 + 1 / 2 ^ 270) (hT : T ≤ 6.31 * κ + 1 / 2 ^ 271)
    (hwC : wC ≤ |wT| * (1 + 1 / 2 ^ 49) + T / 2 ^ 48 + 1 / 2 ^ 47) (hC2 : wC ≤ 2) :
    wC ≤ min (6.31 * κ * h * q + κ / 2 ^ 43) 2 + 1 / 2 ^ 46 := by
  rw [abs_of_nonneg wT0] at hwC
  have e1 := mul_le_mul_of_nonneg_right hwT (by norm_num : (0 : ℝ) ≤ 1 + 1 / 2 ^ 49)
  have e2 : 0 ≤ κ * (h * q) := mul_nonneg κ0 hq
  have e3 : wC - 1 / 2 ^ 46 ≤ min (6.31 * κ * h * q + κ / 2 ^ 43) 2 :=
    le_min (by linarith) (by linarith)
  linarith

theorem prod_arith {wC mC wP mP δ M c m : ℝ} (hc : wC ≤ c) (wC0 : 0 ≤ wC) (mC1 : mC ≤ 1)
    (hmC : mC ≤ m) (δ0 : 0 ≤ δ) (M0 : 0 ≤ M)
    (hw : wP ≤ M * |wC| + |δ| * mC + 2 * (M * mC / 2 ^ 51 + 1 / 2 ^ 1073))
    (hm : mP ≤ M * mC * (1 + 1 / 2 ^ 51) + 1 / 2 ^ 1073) :
    wP ≤ M * (c + 1 / 2 ^ 50) + δ * m + 1 / 2 ^ 1072 ∧
      mP ≤ M * (1 + 1 / 2 ^ 51) + 1 / 2 ^ 1073 := by
  rw [abs_of_nonneg wC0, abs_of_nonneg δ0] at hw
  have e1 := mul_le_mul_of_nonneg_left hc M0
  have e2 := mul_le_mul_of_nonneg_left hmC δ0
  have e3 := mul_le_mul_of_nonneg_left mC1 M0
  constructor <;> linarith

/-- The product of `[zl, zh]` with an interval `C` in `[-1, 1]` that is at most `c` wide and
contains `t`: the bound multiplies the width of `[zl, zh]` by `min(1, |t| + c)`, a bound of the
magnitude of `C`. -/
theorem cellProd_width {C : Interval} {c t : ℝ} (bC : Bounded C 1) (cC : Contains C t)
    (hc : wd C ≤ c) {zl zh : Float} (hz : value zl.toBits ≤ value zh.toBits)
    (hs : (mul ⟨0, zl, zh⟩ C).status = 0) :
    wd (mul ⟨0, zl, zh⟩ C) ≤ max |value zl.toBits| |value zh.toBits| * (c + 1 / 2 ^ 50) +
        (value zh.toBits - value zl.toBits) * min 1 (|t| + c) + 1 / 2 ^ 1072 ∧
      mg (mul ⟨0, zl, zh⟩ C) ≤
        max |value zl.toBits| |value zh.toBits| * (1 + 1 / 2 ^ 51) + 1 / 2 ^ 1073 := by
  obtain ⟨hw, hm⟩ := mul_width hs
  obtain ⟨-, -, -, l1, l2⟩ := cC
  have wC0 : 0 ≤ wd C := by simp only [wd]; linarith
  have hc' : value C.hi.toBits - value C.lo.toBits ≤ c := hc
  have a1 := neg_abs_le t
  have a2 := le_abs_self t
  have hmC : mg C ≤ min 1 (|t| + c) :=
    le_min (max_le bC.2.2.2.1 bC.2.2.2.2)
      (max_le (abs_le.mpr ⟨by linarith, by linarith⟩) (abs_le.mpr ⟨by linarith, by linarith⟩))
  exact prod_arith hc wC0 (max_le bC.2.2.2.1 bC.2.2.2.2) hmC
    (sub_nonneg.mpr hz) ((abs_nonneg _).trans (le_max_left _ _)) hw hm

/-- **The width of a cell's integrand.**  On a cell `[x, y]` of `[0, L]` with an interval
`[zl, zh]` of `z`, `cellCos` is at most
`M (c + 2^-50) + (zh - zl) min(1, |cos(2πkx/L)| + c) + 2^-1072` wide, with
`c = min(6.31 |k| (y - x) / L + |k| 2^-43, 2) + 2^-46` and `M = max(|zl|, |zh|)`, and at most
`M (1 + 2^-51) + 2^-1073` in magnitude; `cellSin` likewise with the sine. -/
theorem cell_width {L : Float} {k : Int64} (hk : k.toInt.natAbs ≤ 2 ^ 53)
    (hL : Finite L.toBits) (hl : 1 / 2 ^ 400 ≤ value L.toBits) (hh : value L.toBits ≤ 2 ^ 400)
    {x y zl zh : Float} (fx : Finite x.toBits) (fy : Finite y.toBits) (hx0 : 0 ≤ value x.toBits)
    (hxy : value x.toBits ≤ value y.toBits) (hyL : value y.toBits ≤ value L.toBits)
    (fzl : Finite zl.toBits) (fzh : Finite zh.toBits) (hz : value zl.toBits ≤ value zh.toBits)
    (bzl : |value zl.toBits| ≤ 2 ^ 400) (bzh : |value zh.toBits| ≤ 2 ^ 400) :
    (wd (cellCos Trig.invPi Trig.halfPi (frequency L k) zl zh x y) ≤
        max |value zl.toBits| |value zh.toBits| *
          (min (6.31 * |(k.toInt : ℝ)| * (value y.toBits - value x.toBits) *
            (1 / value L.toBits) + |(k.toInt : ℝ)| / 2 ^ 43) 2 + 1 / 2 ^ 46 + 1 / 2 ^ 50) +
          (value zh.toBits - value zl.toBits) *
            min 1 (|Real.cos (2 * Real.pi * (k.toInt : ℝ) / value L.toBits * value x.toBits)| +
              (min (6.31 * |(k.toInt : ℝ)| * (value y.toBits - value x.toBits) *
                (1 / value L.toBits) + |(k.toInt : ℝ)| / 2 ^ 43) 2 + 1 / 2 ^ 46)) +
          1 / 2 ^ 1072 ∧
      mg (cellCos Trig.invPi Trig.halfPi (frequency L k) zl zh x y) ≤
        max |value zl.toBits| |value zh.toBits| * (1 + 1 / 2 ^ 51) + 1 / 2 ^ 1073) ∧
    (wd (cellSin Trig.invPi Trig.halfPi (frequency L k) zl zh x y) ≤
        max |value zl.toBits| |value zh.toBits| *
          (min (6.31 * |(k.toInt : ℝ)| * (value y.toBits - value x.toBits) *
            (1 / value L.toBits) + |(k.toInt : ℝ)| / 2 ^ 43) 2 + 1 / 2 ^ 46 + 1 / 2 ^ 50) +
          (value zh.toBits - value zl.toBits) *
            min 1 (|Real.sin (2 * Real.pi * (k.toInt : ℝ) / value L.toBits * value x.toBits)| +
              (min (6.31 * |(k.toInt : ℝ)| * (value y.toBits - value x.toBits) *
                (1 / value L.toBits) + |(k.toInt : ℝ)| / 2 ^ 43) 2 + 1 / 2 ^ 46)) +
          1 / 2 ^ 1072 ∧
      mg (cellSin Trig.invPi Trig.halfPi (frequency L k) zl zh x y) ≤
        max |value zl.toBits| |value zh.toBits| * (1 + 1 / 2 ^ 51) + 1 / 2 ^ 1073) := by
  have hp : 0 < value L.toBits := lt_of_lt_of_le (by positivity) hl
  obtain ⟨⟨bc, -⟩, ⟨bs, -⟩⟩ := cell_bounded hk hL hl hh fx fy hx0 hxy hyL fzl fzh hz bzl bzh
  obtain ⟨bt, ct⟩ := phase_bounded hk hL hl hh fx fy hx0 hxy hyL
  obtain ⟨wT, mT⟩ := phase_width hk hL hl hh fx fy hx0 hxy hyL
  have bT := bounded_of_mg bt.1 bt.2.1 bt.2.2.1 mT
  have κ0 : 0 ≤ |(k.toInt : ℝ)| := abs_nonneg _
  have κ1 : |(k.toInt : ℝ)| ≤ 2 ^ 53 := by
    rw [← Int.cast_abs, Int.abs_eq_natAbs]; exact_mod_cast hk
  have hT : 6.31 * |(k.toInt : ℝ)| + 1 / 2 ^ 271 ≤ 2 ^ 800 := by linarith
  have wT0 : 0 ≤ wd (mul (frequency L k) ⟨0, x, y⟩) := by
    simp only [wd]; linarith [ct.2.2.2.1, ct.2.2.2.2]
  have hq : 0 ≤ (value y.toBits - value x.toBits) * (1 / value L.toBits) :=
    mul_nonneg (sub_nonneg.mpr hxy) (one_div_pos.mpr hp).le
  have cosB := cosI_bounded bt (by norm_num) ct
  have sinB := sinI_bounded bt (by norm_num) ct
  have cosW := sinusoid_arith κ0 hq wT0 wT le_rfl (cosI_width bT hT) (by
    simp only [wd]; linarith [(abs_le.mp cosB.2.2.2.1).1, (abs_le.mp cosB.2.2.2.2).2])
  have sinW := sinusoid_arith κ0 hq wT0 wT le_rfl (sinI_width bT hT) (by
    simp only [wd]; linarith [(abs_le.mp sinB.2.2.2.1).1, (abs_le.mp sinB.2.2.2.2).2])
  have pc := cellProd_width cosB ((cosI_sound cosB.1).2 _ ct) cosW hz bc.1
  have ps := cellProd_width sinB ((sinI_sound sinB.1).2 _ ct) sinW hz bs.1
  exact ⟨pc, ps⟩

/-! ### The means -/

/-- The widths of the cells of a mesh of `[0, L]` sum to `L`. -/
theorem width_sum {xs : Array Float} {L : Float} (hN : ValidNodes xs 0.0 L) {n : ℕ}
    (hsz : xs.size = n + 1) : ∑ i ∈ Finset.range n, width xs i = value L.toBits := by
  simp only [width]
  rw [Finset.sum_range_sub (fun i => node xs i)]
  have h0 : node xs 0 = 0 := by rw [hN.2.2.2.2.1, zero_lit_value.2]
  have hNn : node xs n = value L.toBits := by
    rw [← hN.2.2.2.2.2.1, hsz]; rfl
  rw [h0, hNn, sub_zero]

theorem mean_arith {wM wI P S V nn q : ℝ} (q0 : 0 ≤ q) (hq : q ≤ 2 ^ 400) (S0 : 0 ≤ S)
    (V0 : 0 ≤ V) (n0 : 0 ≤ nn) (hn : nn ≤ 2 ^ 29)
    (hI : wI ≤ P + 2 * ((nn + 2) * (S / 2 ^ 48 + 1 / 2 ^ 1071) + V / 2 ^ 1073))
    (hM : wM ≤ wI * q + 2 * ((S + ((nn + 2) * (S / 2 ^ 48 + 1 / 2 ^ 1071) +
      V / 2 ^ 1073)) * q / 2 ^ 51 + 1 / 2 ^ 1073)) :
    wM ≤ P * q + (nn + 3) * S * q / 2 ^ 46 + V * q / 2 ^ 1071 + 1 / 2 ^ 600 := by
  have e1 := mul_le_mul_of_nonneg_right hI q0
  have e2 : nn * q ≤ 2 ^ 29 * 2 ^ 400 := mul_le_mul hn hq q0 (by norm_num)
  have e3 : 0 ≤ S * q := mul_nonneg S0 q0
  have e4 : 0 ≤ nn * S * q := mul_nonneg (mul_nonneg n0 S0) q0
  have e5 : 0 ≤ V * q := mul_nonneg V0 q0
  linarith

/-- **The width of a mean.**  For cells' intervals at most `w i` wide and at most `m i ≤ 2^401` in
magnitude on a mesh of `[0, L]` of `n < 2^29` cells, `mean` is at most
`(1/L) Σᵢ hᵢ w i + (n + 3) 2^-46 (1/L) Σᵢ hᵢ m i + 2^-1071 (1/L) Σᵢ m i + 2^-600` wide. -/
theorem mean_width {xs : Array Float} {cells : Array Interval} {n : UInt64} {L : Float}
    (h1 : xs.size < 2 ^ 64) (hn : n.toNat < 2 ^ 29) (hN : ValidNodes xs 0.0 L)
    (hsz : xs.size = n.toNat + 1) (hl : 1 / 2 ^ 400 ≤ value L.toBits)
    (hh : value L.toBits ≤ 2 ^ 400)
    (hc : ∀ i < n.toNat, Bounded cells[i]! (2 ^ 401) ∧
      value cells[i]!.lo.toBits ≤ value cells[i]!.hi.toBits)
    {w m : ℕ → ℝ} (hw : ∀ i < n.toNat, wd cells[i]! ≤ w i)
    (hm : ∀ i < n.toNat, mg cells[i]! ≤ m i) (hm1 : ∀ i < n.toNat, m i ≤ 2 ^ 401) :
    wd (mean xs cells n L) ≤
      (∑ i ∈ Finset.range n.toNat, width xs i * w i) * (1 / value L.toBits) +
        (n.toNat + 3) * (∑ i ∈ Finset.range n.toNat, width xs i * m i) *
          (1 / value L.toBits) / 2 ^ 46 +
        (∑ i ∈ Finset.range n.toNat, m i) * (1 / value L.toBits) / 2 ^ 1071 + 1 / 2 ^ 600 := by
  have hp : 0 < value L.toBits := lt_of_lt_of_le (by positivity) hl
  have hL : Finite L.toBits := hN.2.2.1
  have hM := mean_accepts h1 hn hN hsz hl hh hc
  unfold mean at hM ⊢
  generalize hplo : (LeanExe.build n fun i => cells[i.toNat]!.lo) = plo at hM ⊢
  generalize hphi : (LeanExe.build n fun i => cells[i.toNat]!.hi) = phi at hM ⊢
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
  have hwid := width_sum hN hsz
  have wnn : ∀ i ∈ Finset.range n.toNat, 0 ≤ width xs i := fun i hi =>
    width_nonneg hV (by rw [hs1]; exact Finset.mem_range.mp hi)
  have hacc := (div_sound hM).1
  have h2' : plo.size < 2 ^ 64 := by rw [hs1]; omega
  have h3' : phi.size < 2 ^ 64 := by rw [hs2]; omega
  obtain ⟨fl, fh, hle, -, -⟩ := integratePanels_ends h1 h2' h3' hacc
  obtain ⟨nl, nh⟩ := integratePanels_near h1 (by rw [hs1]; exact hn) h3' hacc
  obtain ⟨pl, -⟩ := panel_abs_le hV
  rw [hs1] at nl nh
  have hdiff : panelHigh xs plo phi - panelLow xs plo ≤
      ∑ i ∈ Finset.range n.toNat, width xs i * w i := by
    unfold panelHigh panelLow
    rw [hs1, ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun i hi => ?_
    have hi' := Finset.mem_range.mp hi
    obtain ⟨e1, e2⟩ := hget i hi'
    rw [e1, e2, ← mul_sub]
    exact mul_le_mul_of_nonneg_left (hw i hi') (wnn i hi)
  have hmag : panelMag xs plo phi ≤ ∑ i ∈ Finset.range n.toNat, width xs i * m i := by
    unfold panelMag
    rw [hs1]
    refine Finset.sum_le_sum fun i hi => ?_
    have hi' := Finset.mem_range.mp hi
    obtain ⟨e1, e2⟩ := hget i hi'
    rw [e1, e2]
    exact mul_le_mul_of_nonneg_left (hm i hi') (wnn i hi)
  have hZ : valueMag plo phi ≤ ∑ i ∈ Finset.range n.toNat, m i := by
    unfold valueMag
    rw [hs1]
    refine Finset.sum_le_sum fun i hi => ?_
    have hi' := Finset.mem_range.mp hi
    obtain ⟨e1, e2⟩ := hget i hi'
    rw [e1, e2]
    exact hm i hi'
  have hV1 : ∑ i ∈ Finset.range n.toNat, m i ≤ (n.toNat : ℝ) * 2 ^ 401 := by
    calc ∑ i ∈ Finset.range n.toNat, m i ≤ ∑ _i ∈ Finset.range n.toNat, (2 : ℝ) ^ 401 :=
          Finset.sum_le_sum fun i hi => hm1 i (Finset.mem_range.mp hi)
      _ = (n.toNat : ℝ) * 2 ^ 401 := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hV0 : 0 ≤ ∑ i ∈ Finset.range n.toNat, m i := (valueMag_nonneg plo phi).trans hZ
  have hnR : (n.toNat : ℝ) ≤ 2 ^ 29 := by exact_mod_cast hn.le
  have n0 : (0 : ℝ) ≤ n.toNat := Nat.cast_nonneg _
  set S := ∑ i ∈ Finset.range n.toNat, width xs i * m i with hSdef
  set P := ∑ i ∈ Finset.range n.toNat, width xs i * w i with hPdef
  set V := ∑ i ∈ Finset.range n.toNat, m i with hVdef
  have hS0 : 0 ≤ S := (panelMag_nonneg hV).trans hmag
  have hSl : S ≤ 2 ^ 401 * value L.toBits := by
    rw [hSdef, ← hwid, Finset.mul_sum]
    exact Finset.sum_le_sum fun i hi => by
      rw [mul_comm (2 ^ 401 : ℝ)]
      exact mul_le_mul_of_nonneg_left (hm1 i (Finset.mem_range.mp hi)) (wnn i hi)
  have hDD : ((n.toNat : ℝ) + 2) * (panelMag xs plo phi / 2 ^ 48 + 1 / 2 ^ 1071) +
        valueMag plo phi / 2 ^ 1073 ≤
      ((n.toNat : ℝ) + 2) * (S / 2 ^ 48 + 1 / 2 ^ 1071) + V / 2 ^ 1073 := by
    have := mul_le_mul_of_nonneg_left hmag (by positivity : (0 : ℝ) ≤ n.toNat + 2)
    linarith
  have wI : wd (integratePanels xs plo phi 0.0 L) ≤ P + 2 * (((n.toNat : ℝ) + 2) *
      (S / 2 ^ 48 + 1 / 2 ^ 1071) + V / 2 ^ 1073) := by
    simp only [wd]
    have a1 := (abs_le.mp nl).1
    have a2 := (abs_le.mp nh).2
    linarith
  have bI : Bounded (integratePanels xs plo phi 0.0 L) (S + (((n.toNat : ℝ) + 2) *
      (S / 2 ^ 48 + 1 / 2 ^ 1071) + V / 2 ^ 1073)) := by
    refine ⟨hacc, fl, fh, ?_, ?_⟩
    · have := abs_sub_abs_le_abs_sub (value (integratePanels xs plo phi 0.0 L).lo.toBits)
        (panelLow xs plo)
      linarith
    · have := abs_sub_abs_le_abs_sub (value (integratePanels xs plo phi 0.0 L).hi.toBits)
        (panelHigh xs plo phi)
      obtain ⟨-, ph⟩ := panel_abs_le hV
      linarith
  have hW : (S + (((n.toNat : ℝ) + 2) * (S / 2 ^ 48 + 1 / 2 ^ 1071) +
      V / 2 ^ 1073)) / value L.toBits ≤ 2 ^ 800 := by
    rw [div_le_iff₀ hp]
    have e1 : (n.toNat : ℝ) * S ≤ 2 ^ 29 * (2 ^ 401 * value L.toBits) :=
      mul_le_mul hnR hSl hS0 (by norm_num)
    have e2 : (2 : ℝ) ^ 800 * (1 / 2 ^ 400) ≤ 2 ^ 800 * value L.toBits :=
      mul_le_mul_of_nonneg_left hl (by norm_num)
    linarith
  obtain ⟨-, wO, -⟩ := div_point_width bI hL hp hW
  have wI0 : 0 ≤ wd (integratePanels xs plo phi 0.0 L) := by simp only [wd]; linarith
  rw [abs_of_nonneg wI0] at wO
  have q0 : 0 ≤ 1 / value L.toBits := (one_div_pos.mpr hp).le
  have hq : 1 / value L.toBits ≤ 2 ^ 400 := by
    rw [div_le_iff₀ hp]
    have : (2 : ℝ) ^ 400 * (1 / 2 ^ 400) ≤ 2 ^ 400 * value L.toBits :=
      mul_le_mul_of_nonneg_left hl (by norm_num)
    linarith
  set q := 1 / value L.toBits with hq'
  have dv : ∀ x : ℝ, x / value L.toBits = x * q := fun x => by rw [hq']; ring
  simp only [dv] at wO
  exact mean_arith q0 hq hS0 hV0 n0 hnR wI wO

/-! ### The modes -/

/-- The width `zhi[i] - zlo[i]` of the interval of `z` on cell `i`. -/
noncomputable def zWidth (zlo zhi : Array Float) (i : ℕ) : ℝ :=
  value zhi[i]!.toBits - value zlo[i]!.toBits

/-- The larger magnitude `max(|zlo[i]|, |zhi[i]|)` of the ends of the interval of `z` on
cell `i`. -/
noncomputable def zMag (zlo zhi : Array Float) (i : ℕ) : ℝ :=
  max |value zlo[i]!.toBits| |value zhi[i]!.toBits|

/-- **The bound of the coefficients' widths.**  For the sinusoid `trig`, `Real.cos` for the real
part and `Real.sin` for the imaginary part, a mode `k` with `|k| = κ`, and a mesh `xs` of
`[0, ℓ]` whose `N` cells have the left ends `xᵢ = node xs i`, the widths `hᵢ = width xs i`, and
intervals of `z` of the widths `δᵢ = zWidth zlo zhi i` and the magnitudes `Mᵢ = zMag zlo zhi i`,
the bound is
`(1/ℓ) Σᵢ hᵢ (δᵢ min(1, |trig(2πκxᵢ/ℓ)| + aᵢ + 2^-46) + Mᵢ min(aᵢ, 2)) + (N + 6) 2^-46 (1/ℓ)
Σᵢ hᵢ Mᵢ + 2^-1070 (1/ℓ) Σᵢ Mᵢ + 2^-590` with `aᵢ = 6.31 κ hᵢ / ℓ + κ 2^-43`.  The first sum
bounds the width of the program's method on each cell: the enclosure of `cos(ωs)` or `sin(ωs)`,
`ω = 2πκ/ℓ`, over a cell of phase width `ω hᵢ` is about `ω hᵢ` wide, with `6.31 > 2π` and
`κ 2^-43` covering the rounding of `ω` and of the phase, and never more than 2 wide, since it is
clamped to `[-1, 1]`; it contains the sinusoid's value at `xᵢ`, so its magnitude, the factor of
`δᵢ`, is at most `min(1, |trig(2πκxᵢ/ℓ)| + aᵢ + 2^-46)`.  The second term bounds the rounding of
the products, the sum, and the division, and the last two terms the underflow. -/
noncomputable def coeffWidth (trig : ℝ → ℝ) (xs zlo zhi : Array Float) (ℓ κ : ℝ) : ℝ :=
  (∑ i ∈ Finset.range zlo.size, width xs i *
      (zWidth zlo zhi i * min 1 (|trig (2 * Real.pi * κ * node xs i / ℓ)| +
          6.31 * κ * width xs i / ℓ + κ / 2 ^ 43 + 1 / 2 ^ 46) +
        zMag zlo zhi i * min (6.31 * κ * width xs i / ℓ + κ / 2 ^ 43) 2)) / ℓ +
    (zlo.size + 6) / 2 ^ 46 * (∑ i ∈ Finset.range zlo.size, width xs i * zMag zlo zhi i) / ℓ +
    (∑ i ∈ Finset.range zlo.size, zMag zlo zhi i) / 2 ^ 1070 / ℓ + 1 / 2 ^ 590

/-- The sinusoids at `c k` and at `c |k|` have the same magnitude. -/
theorem abs_trig_sign (c k : ℝ) :
    |Real.cos (c * k)| = |Real.cos (c * |k|)| ∧ |Real.sin (c * k)| = |Real.sin (c * |k|)| := by
  rcases le_total 0 k with h | h
  · rw [abs_of_nonneg h]; exact ⟨rfl, rfl⟩
  · rw [abs_of_nonpos h, mul_neg, Real.cos_neg, Real.sin_neg, abs_neg]; exact ⟨rfl, rfl⟩

theorem sum_split (n : ℕ) (h a b : ℕ → ℝ) (c d : ℝ) :
    ∑ i ∈ Finset.range n, h i * (a i + c * b i + d) =
      ∑ i ∈ Finset.range n, h i * a i + c * ∑ i ∈ Finset.range n, h i * b i +
        d * ∑ i ∈ Finset.range n, h i := by
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem sum_affine (n : ℕ) (b : ℕ → ℝ) (c d : ℝ) :
    ∑ i ∈ Finset.range n, (c * b i + d) = c * ∑ i ∈ Finset.range n, b i + d * n := by
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_range,
    nsmul_eq_mul, mul_comm (n : ℝ)]

theorem sum_split' (n : ℕ) (h b : ℕ → ℝ) (c d : ℝ) :
    ∑ i ∈ Finset.range n, h i * (c * b i + d) =
      c * ∑ i ∈ Finset.range n, h i * b i + d * ∑ i ∈ Finset.range n, h i := by
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem coeff_arith {X A B ℓ q nn W : ℝ} (hq : ℓ * q = 1) (q0 : 0 ≤ q) (hq4 : q ≤ 2 ^ 400)
    (A0 : 0 ≤ A) (B0 : 0 ≤ B) (n0 : 0 ≤ nn) (hn : nn ≤ 2 ^ 29)
    (hW : W ≤ (X + 1 / 2 ^ 45 * A + 1 / 2 ^ 1072 * ℓ) * q +
      (nn + 3) * ((1 + 1 / 2 ^ 51) * A + 1 / 2 ^ 1073 * ℓ) * q / 2 ^ 46 +
      ((1 + 1 / 2 ^ 51) * B + 1 / 2 ^ 1073 * nn) * q / 2 ^ 1071 + 1 / 2 ^ 600) :
    W ≤ X * q + (nn + 6) / 2 ^ 46 * A * q + B / 2 ^ 1070 * q + 1 / 2 ^ 590 := by
  have e1 : 0 ≤ A * q := mul_nonneg A0 q0
  have e6 : nn * (A * q) ≤ 2 ^ 29 * (A * q) := mul_le_mul_of_nonneg_right hn e1
  have e2 : 0 ≤ B * q := mul_nonneg B0 q0
  have e3 : 0 ≤ nn * A * q := mul_nonneg (mul_nonneg n0 A0) q0
  have e5 : nn * q ≤ 2 ^ 29 * 2 ^ 400 := mul_le_mul hn hq4 q0 (by norm_num)
  have e4 : nn * ℓ * q = nn := by rw [mul_assoc, hq, mul_one]
  linarith

theorem neg_wd {X : Interval} (hs : X.status = 0) (fl : Finite X.lo.toBits)
    (fh : Finite X.hi.toBits) : wd (neg X) = wd X := by
  have e : neg X = ⟨0, -X.hi, -X.lo⟩ := by unfold neg; rw [beq_iff_eq.mpr hs]; rfl
  rw [e]
  simp only [wd]
  rw [(neg_value fl).2, (neg_value fh).2]
  ring

/-- The cells' intervals of one mode: accepted, ordered, and bounded in width and magnitude. -/
theorem cells_width {xs zlo zhi : Array Float} {L : Float} {k : Int64}
    (hn : zlo.size < 2 ^ 29) (hV : ValidMesh xs zlo zhi 0.0 L)
    (hk : k.toInt.natAbs ≤ 2 ^ 53) (hl : 1 / 2 ^ 400 ≤ value L.toBits)
    (hh : value L.toBits ≤ 2 ^ 400)
    (hz : ∀ i < zlo.size, |value zlo[i]!.toBits| ≤ 2 ^ 400 ∧ |value zhi[i]!.toBits| ≤ 2 ^ 400)
    {i : ℕ} (hi : i < zlo.size) :
    ((Bounded (cosCells Trig.invPi Trig.halfPi xs zlo zhi L k)[i]! (2 ^ 401) ∧
          value (cosCells Trig.invPi Trig.halfPi xs zlo zhi L k)[i]!.lo.toBits ≤
            value (cosCells Trig.invPi Trig.halfPi xs zlo zhi L k)[i]!.hi.toBits) ∧
        wd (cosCells Trig.invPi Trig.halfPi xs zlo zhi L k)[i]! ≤
          zWidth zlo zhi i * min 1 (|Real.cos (2 * Real.pi * |(k.toInt : ℝ)| * node xs i /
            value L.toBits)| + 6.31 * |(k.toInt : ℝ)| * width xs i * (1 / value L.toBits) +
            |(k.toInt : ℝ)| / 2 ^ 43 + 1 / 2 ^ 46) +
          zMag zlo zhi i * min (6.31 * |(k.toInt : ℝ)| * width xs i * (1 / value L.toBits) +
            |(k.toInt : ℝ)| / 2 ^ 43) 2 + 1 / 2 ^ 45 * zMag zlo zhi i + 1 / 2 ^ 1072 ∧
        mg (cosCells Trig.invPi Trig.halfPi xs zlo zhi L k)[i]! ≤
          (1 + 1 / 2 ^ 51) * zMag zlo zhi i + 1 / 2 ^ 1073) ∧
      ((Bounded (sinCells Trig.invPi Trig.halfPi xs zlo zhi L k)[i]! (2 ^ 401) ∧
          value (sinCells Trig.invPi Trig.halfPi xs zlo zhi L k)[i]!.lo.toBits ≤
            value (sinCells Trig.invPi Trig.halfPi xs zlo zhi L k)[i]!.hi.toBits) ∧
        wd (sinCells Trig.invPi Trig.halfPi xs zlo zhi L k)[i]! ≤
          zWidth zlo zhi i * min 1 (|Real.sin (2 * Real.pi * |(k.toInt : ℝ)| * node xs i /
            value L.toBits)| + 6.31 * |(k.toInt : ℝ)| * width xs i * (1 / value L.toBits) +
            |(k.toInt : ℝ)| / 2 ^ 43 + 1 / 2 ^ 46) +
          zMag zlo zhi i * min (6.31 * |(k.toInt : ℝ)| * width xs i * (1 / value L.toBits) +
            |(k.toInt : ℝ)| / 2 ^ 43) 2 + 1 / 2 ^ 45 * zMag zlo zhi i + 1 / 2 ^ 1072 ∧
        mg (sinCells Trig.invPi Trig.halfPi xs zlo zhi L k)[i]! ≤
          (1 + 1 / 2 ^ 51) * zMag zlo zhi i + 1 / 2 ^ 1073) := by
  have hp : 0 < value L.toBits := lt_of_lt_of_le (by positivity) hl
  have h2 : zlo.size < 2 ^ 64 := hn.trans (by norm_num)
  have hnn : zlo.size.toUInt64.toNat = zlo.size := toNat_toUInt64 h2
  have hL : Finite L.toBits := hV.2.2.1.2.2.1
  have hxs := hV.2.2.1.2.2.2.1
  have hsz := hV.1
  obtain ⟨n0, -⟩ := node_mem hV (i := i) hi.le
  obtain ⟨-, nL⟩ := node_mem hV (i := i + 1) hi
  obtain ⟨fz1, fz2, hzle⟩ := hV.2.2.2 i hi
  have fx := hxs i (by omega)
  have fy := hxs (i + 1) (by omega)
  have hmono := hV.2.2.1.2.2.2.2.2.2 i (by omega)
  obtain ⟨⟨bc, oc⟩, ⟨bs, os⟩⟩ :=
    cell_bounded hk hL hl hh fx fy n0 hmono nL fz1 fz2 hzle (hz i hi).1 (hz i hi).2
  obtain ⟨⟨wc, mc⟩, ⟨ws, ms⟩⟩ :=
    cell_width hk hL hl hh fx fy n0 hmono nL fz1 fz2 hzle (hz i hi).1 (hz i hi).2
  have hi' : i < zlo.size.toUInt64.toNat := by rw [hnn]; exact hi
  have gc : (cosCells Trig.invPi Trig.halfPi xs zlo zhi L k)[i]! =
      cellCos Trig.invPi Trig.halfPi (frequency L k) zlo[i]! zhi[i]! xs[i]! xs[i + 1]! := by
    simp only [cosCells]
    rw [LeanExe.Dialect.build_get hi', ofNat_toNat (by omega), ofNat_succ_toNat (by omega)]
  have gs : (sinCells Trig.invPi Trig.halfPi xs zlo zhi L k)[i]! =
      cellSin Trig.invPi Trig.halfPi (frequency L k) zlo[i]! zhi[i]! xs[i]! xs[i + 1]! := by
    simp only [sinCells]
    rw [LeanExe.Dialect.build_get hi', ofNat_toNat (by omega), ofNat_succ_toNat (by omega)]
  rw [gc, gs]
  have M0 : 0 ≤ zMag zlo zhi i := (abs_nonneg _).trans (le_max_left _ _)
  have δ0 : 0 ≤ zWidth zlo zhi i := sub_nonneg.mpr hzle
  obtain ⟨tc, tsn⟩ := abs_trig_sign (2 * Real.pi / value L.toBits * value xs[i]!.toBits)
    (k.toInt : ℝ)
  have e1 : 2 * Real.pi * (k.toInt : ℝ) / value L.toBits * value xs[i]!.toBits =
      2 * Real.pi / value L.toBits * value xs[i]!.toBits * (k.toInt : ℝ) := by ring
  have e2 : 2 * Real.pi * |(k.toInt : ℝ)| * value xs[i]!.toBits / value L.toBits =
      2 * Real.pi / value L.toBits * value xs[i]!.toBits * |(k.toInt : ℝ)| := by ring
  simp only [zWidth, zMag, width, node] at M0 δ0 ⊢
  rw [e1] at wc ws
  rw [e2]
  set a := 6.31 * |(k.toInt : ℝ)| * (value xs[i + 1]!.toBits - value xs[i]!.toBits) *
    (1 / value L.toBits) + |(k.toInt : ℝ)| / 2 ^ 43 with ha
  have am := min_le_left a 2
  have fc : min 1 (|Real.cos (2 * Real.pi / value L.toBits * value xs[i]!.toBits *
        (k.toInt : ℝ))| + (min a 2 + 1 / 2 ^ 46)) ≤
      min 1 (|Real.cos (2 * Real.pi / value L.toBits * value xs[i]!.toBits *
        |(k.toInt : ℝ)|)| + 6.31 * |(k.toInt : ℝ)| * (value xs[i + 1]!.toBits -
          value xs[i]!.toBits) * (1 / value L.toBits) + |(k.toInt : ℝ)| / 2 ^ 43 + 1 / 2 ^ 46) :=
    min_le_min le_rfl (by rw [tc]; linarith)
  have fs : min 1 (|Real.sin (2 * Real.pi / value L.toBits * value xs[i]!.toBits *
        (k.toInt : ℝ))| + (min a 2 + 1 / 2 ^ 46)) ≤
      min 1 (|Real.sin (2 * Real.pi / value L.toBits * value xs[i]!.toBits *
        |(k.toInt : ℝ)|)| + 6.31 * |(k.toInt : ℝ)| * (value xs[i + 1]!.toBits -
          value xs[i]!.toBits) * (1 / value L.toBits) + |(k.toInt : ℝ)| / 2 ^ 43 + 1 / 2 ^ 46) :=
    min_le_min le_rfl (by rw [tsn]; linarith)
  have gc' := mul_le_mul_of_nonneg_left fc δ0
  have gs' := mul_le_mul_of_nonneg_left fs δ0
  exact ⟨⟨⟨bc, oc⟩, by linarith, by linarith⟩, ⟨⟨bs, os⟩, by linarith, by linarith⟩⟩

/-- **The width of one mode.**  On a mesh of `[0, L]` of fewer than `2^29` cells with
`2^-400 ≤ L ≤ 2^400`, `|k| ≤ 2^53`, and cells' intervals at most `2^400` in magnitude, the real
interval of `modeCoeff` is at most `coeffWidth Real.cos xs zlo zhi L |k|` wide and the imaginary
interval at most `coeffWidth Real.sin xs zlo zhi L |k|`. -/
theorem modeCoeff_width {xs zlo zhi : Array Float} {L : Float} {k : Int64}
    (h1 : xs.size < 2 ^ 64) (hn : zlo.size < 2 ^ 29) (hV : ValidMesh xs zlo zhi 0.0 L)
    (hk : k.toInt.natAbs ≤ 2 ^ 53) (hl : 1 / 2 ^ 400 ≤ value L.toBits)
    (hh : value L.toBits ≤ 2 ^ 400)
    (hz : ∀ i < zlo.size, |value zlo[i]!.toBits| ≤ 2 ^ 400 ∧ |value zhi[i]!.toBits| ≤ 2 ^ 400) :
    wd (modeCoeff Trig.invPi Trig.halfPi xs zlo zhi L k).1 ≤
        coeffWidth Real.cos xs zlo zhi (value L.toBits) |(k.toInt : ℝ)| ∧
      wd (modeCoeff Trig.invPi Trig.halfPi xs zlo zhi L k).2 ≤
        coeffWidth Real.sin xs zlo zhi (value L.toBits) |(k.toInt : ℝ)| := by
  have hp : 0 < value L.toBits := lt_of_lt_of_le (by positivity) hl
  have h2 : zlo.size < 2 ^ 64 := hn.trans (by norm_num)
  have hnn : zlo.size.toUInt64.toNat = zlo.size := toNat_toUInt64 h2
  have hcell := fun i (hi : i < zlo.size) => cells_width (k := k) hn hV hk hl hh hz hi
  have hm1 : ∀ i < zlo.size, (1 + 1 / 2 ^ 51) * zMag zlo zhi i + 1 / 2 ^ 1073 ≤ (2 : ℝ) ^ 401 :=
    fun i hi => by
      have : zMag zlo zhi i ≤ 2 ^ 400 := max_le (hz i hi).1 (hz i hi).2
      linarith
  have hw := width_sum hV.2.2.1 hV.1
  have mc := mean_width (cells := cosCells Trig.invPi Trig.halfPi xs zlo zhi L k)
    (n := zlo.size.toUInt64) h1 (by rw [hnn]; exact hn) hV.2.2.1 (by rw [hnn]; exact hV.1) hl hh
    (fun i hi => by rw [hnn] at hi; exact (hcell i hi).1.1)
    (w := fun i => zWidth zlo zhi i * min 1 (|Real.cos (2 * Real.pi * |(k.toInt : ℝ)| * node xs i /
        value L.toBits)| + 6.31 * |(k.toInt : ℝ)| * width xs i * (1 / value L.toBits) +
        |(k.toInt : ℝ)| / 2 ^ 43 + 1 / 2 ^ 46) +
      zMag zlo zhi i * min (6.31 * |(k.toInt : ℝ)| * width xs i * (1 / value L.toBits) +
        |(k.toInt : ℝ)| / 2 ^ 43) 2 + 1 / 2 ^ 45 * zMag zlo zhi i + 1 / 2 ^ 1072)
    (m := fun i => (1 + 1 / 2 ^ 51) * zMag zlo zhi i + 1 / 2 ^ 1073)
    (fun i hi => by rw [hnn] at hi; exact (hcell i hi).1.2.1)
    (fun i hi => by rw [hnn] at hi; exact (hcell i hi).1.2.2)
    (fun i hi => by rw [hnn] at hi; exact hm1 i hi)
  have ms := mean_width (cells := sinCells Trig.invPi Trig.halfPi xs zlo zhi L k)
    (n := zlo.size.toUInt64) h1 (by rw [hnn]; exact hn) hV.2.2.1 (by rw [hnn]; exact hV.1) hl hh
    (fun i hi => by rw [hnn] at hi; exact (hcell i hi).2.1)
    (w := fun i => zWidth zlo zhi i * min 1 (|Real.sin (2 * Real.pi * |(k.toInt : ℝ)| * node xs i /
        value L.toBits)| + 6.31 * |(k.toInt : ℝ)| * width xs i * (1 / value L.toBits) +
        |(k.toInt : ℝ)| / 2 ^ 43 + 1 / 2 ^ 46) +
      zMag zlo zhi i * min (6.31 * |(k.toInt : ℝ)| * width xs i * (1 / value L.toBits) +
        |(k.toInt : ℝ)| / 2 ^ 43) 2 + 1 / 2 ^ 45 * zMag zlo zhi i + 1 / 2 ^ 1072)
    (m := fun i => (1 + 1 / 2 ^ 51) * zMag zlo zhi i + 1 / 2 ^ 1073)
    (fun i hi => by rw [hnn] at hi; exact (hcell i hi).2.2.1)
    (fun i hi => by rw [hnn] at hi; exact (hcell i hi).2.2.2)
    (fun i hi => by rw [hnn] at hi; exact hm1 i hi)
  have eWc := sum_split zlo.size (width xs)
    (fun i => zWidth zlo zhi i * min 1 (|Real.cos (2 * Real.pi * |(k.toInt : ℝ)| * node xs i /
      value L.toBits)| + 6.31 * |(k.toInt : ℝ)| * width xs i * (1 / value L.toBits) +
      |(k.toInt : ℝ)| / 2 ^ 43 + 1 / 2 ^ 46) +
    zMag zlo zhi i * min (6.31 * |(k.toInt : ℝ)| * width xs i * (1 / value L.toBits) +
      |(k.toInt : ℝ)| / 2 ^ 43) 2)
    (zMag zlo zhi) (1 / 2 ^ 45) (1 / 2 ^ 1072)
  have eWs := sum_split zlo.size (width xs)
    (fun i => zWidth zlo zhi i * min 1 (|Real.sin (2 * Real.pi * |(k.toInt : ℝ)| * node xs i /
      value L.toBits)| + 6.31 * |(k.toInt : ℝ)| * width xs i * (1 / value L.toBits) +
      |(k.toInt : ℝ)| / 2 ^ 43 + 1 / 2 ^ 46) +
    zMag zlo zhi i * min (6.31 * |(k.toInt : ℝ)| * width xs i * (1 / value L.toBits) +
      |(k.toInt : ℝ)| / 2 ^ 43) 2)
    (zMag zlo zhi) (1 / 2 ^ 45) (1 / 2 ^ 1072)
  have eM := sum_split' zlo.size (width xs) (zMag zlo zhi) (1 + 1 / 2 ^ 51) (1 / 2 ^ 1073)
  have eV := sum_affine zlo.size (zMag zlo zhi) (1 + 1 / 2 ^ 51) (1 / 2 ^ 1073)
  rw [hnn] at mc ms
  beta_reduce at mc ms eWc eWs
  rw [eWc, eM, eV, hw] at mc
  rw [eWs, eM, eV, hw] at ms
  have hacc := modeCoeff_accepts h1 hn hV hk hl hh hz
  rw [modeCoeff_eq] at hacc ⊢
  split_ifs at hacc ⊢ with hc
  swap
  · exact absurd hacc (by decide)
  simp only [Bool.and_eq_true, beq_iff_eq] at hc
  obtain ⟨-, hneg⟩ := hc
  have hms := (neg_sound hneg).1
  obtain ⟨y, -, fl, fh, -, -⟩ := mean_nonempty h1 hms
  show wd (mean _ _ _ _) ≤ _ ∧ wd (neg (mean _ _ _ _)) ≤ _
  rw [neg_wd hms fl fh]
  have A0 : 0 ≤ ∑ i ∈ Finset.range zlo.size, width xs i * zMag zlo zhi i :=
    Finset.sum_nonneg fun i hi => mul_nonneg (width_nonneg hV (Finset.mem_range.mp hi))
      ((abs_nonneg _).trans (le_max_left _ _))
  have n0 : (0 : ℝ) ≤ zlo.size := Nat.cast_nonneg _
  have B0 : 0 ≤ ∑ i ∈ Finset.range zlo.size, zMag zlo zhi i :=
    Finset.sum_nonneg fun i _ => (abs_nonneg _).trans (le_max_left _ _)
  have hnR : (zlo.size : ℝ) ≤ 2 ^ 29 := by exact_mod_cast hn.le
  have q0 : 0 ≤ 1 / value L.toBits := (one_div_pos.mpr hp).le
  have hq4 : 1 / value L.toBits ≤ 2 ^ 400 := by
    rw [div_le_iff₀ hp]
    have : (2 : ℝ) ^ 400 * (1 / 2 ^ 400) ≤ 2 ^ 400 * value L.toBits :=
      mul_le_mul_of_nonneg_left hl (by norm_num)
    linarith
  have hq : value L.toBits * (1 / value L.toBits) = 1 := by field_simp
  set q := 1 / value L.toBits with hq'
  have dv : ∀ x : ℝ, x / value L.toBits = x * q := fun x => by rw [hq']; ring
  simp only [coeffWidth, dv] at mc ms ⊢
  exact ⟨coeff_arith hq q0 hq4 A0 B0 n0 hnR mc, coeff_arith hq q0 hq4 A0 B0 n0 hnR ms⟩

/-- **The width of `fourierCoeff`.**  For valid input of fewer than `2^29` cells with
`|k| ≤ 2^53`, `2^-400 ≤ L ≤ 2^400`, and cells' intervals at most `2^400` in magnitude, the
real interval of `fourierCoeff` is at most `coeffWidth Real.cos xs zlo zhi L |k|` wide and the
imaginary interval at most `coeffWidth Real.sin xs zlo zhi L |k|`. -/
theorem fourierCoeff_width {xs zlo zhi : Array Float} {L : Float} {k : Int64}
    (h1 : xs.size < 2 ^ 64) (hn : zlo.size < 2 ^ 29) (h3 : zhi.size < 2 ^ 64)
    (hI : ValidInput xs zlo zhi L) (hk : k.toInt.natAbs ≤ 2 ^ 53)
    (hl : 1 / 2 ^ 400 ≤ value L.toBits) (hh : value L.toBits ≤ 2 ^ 400)
    (hz : ∀ i < zlo.size, |value zlo[i]!.toBits| ≤ 2 ^ 400 ∧ |value zhi[i]!.toBits| ≤ 2 ^ 400) :
    value (fourierCoeff xs zlo zhi L k).1.hi.toBits -
        value (fourierCoeff xs zlo zhi L k).1.lo.toBits ≤
      coeffWidth Real.cos xs zlo zhi (value L.toBits) |(k.toInt : ℝ)| ∧
    value (fourierCoeff xs zlo zhi L k).2.hi.toBits -
        value (fourierCoeff xs zlo zhi L k).2.lo.toBits ≤
      coeffWidth Real.sin xs zlo zhi (value L.toBits) |(k.toInt : ℝ)| := by
  rw [fourierCoeff_eq, ite_eq_left (by
    rw [Bool.and_eq_true, validInput_iff h1 (hn.trans (by norm_num)) h3, modeOk_iff]
    exact ⟨hI, hk⟩)]
  exact modeCoeff_width h1 hn hI.2 hk hl hh hz

/-- **The width of `fourierCoeffs`.**  For valid input of fewer than `2^29` cells with
`K ≤ 2^53`, `2^-400 ≤ L ≤ 2^400`, and cells' intervals at most `2^400` in magnitude,
entry `j`, the mode `j - K`, has a real interval at most `coeffWidth Real.cos xs zlo zhi L |j - K|`
wide and an imaginary interval at most `coeffWidth Real.sin xs zlo zhi L |j - K|`. -/
theorem fourierCoeffs_width {xs zlo zhi : Array Float} {L : Float} {K : UInt64}
    (h1 : xs.size < 2 ^ 64) (hn : zlo.size < 2 ^ 29) (h3 : zhi.size < 2 ^ 64)
    (hI : ValidInput xs zlo zhi L) (hK : K.toNat ≤ 2 ^ 53)
    (hl : 1 / 2 ^ 400 ≤ value L.toBits) (hh : value L.toBits ≤ 2 ^ 400)
    (hz : ∀ i < zlo.size, |value zlo[i]!.toBits| ≤ 2 ^ 400 ∧ |value zhi[i]!.toBits| ≤ 2 ^ 400) :
    ∀ j < 2 * K.toNat + 1,
      value (fourierCoeffs xs zlo zhi L K).rehi[j]!.toBits -
          value (fourierCoeffs xs zlo zhi L K).relo[j]!.toBits ≤
        coeffWidth Real.cos xs zlo zhi (value L.toBits) |(((j : ℤ) - K.toNat : ℤ) : ℝ)| ∧
      value (fourierCoeffs xs zlo zhi L K).imhi[j]!.toBits -
          value (fourierCoeffs xs zlo zhi L K).imlo[j]!.toBits ≤
        coeffWidth Real.sin xs zlo zhi (value L.toBits) |(((j : ℤ) - K.toNat : ℤ) : ℝ)| := by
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
  intro j hj
  rw [fourierCoeffs_eq, ite_eq_left (by
    rw [Bool.and_eq_true, validInput_iff h1 (hn.trans (by norm_num)) h3, decide_eq_true_iff,
      count_le_iff]
    exact ⟨hI, hK⟩), ite_eq_left hm]
  have hj' : j < (2 * K + 1).toNat := by rw [count_toNat hK]; exact hj
  have hjn : (UInt64.ofNat j).toNat = j := ofNat_toNat (by omega)
  simp only [LeanExe.Dialect.build_get hj', hjn]
  obtain ⟨e, hk⟩ := mode_toInt hK hj
  have w := modeCoeff_width h1 hn hI.2 (by rw [e]; exact hk) hl hh hz
    (k := (UInt64.ofNat j).toInt64 - K.toInt64)
  rw [e] at w
  exact w

end Library.Numerics.Integration.Fourier
