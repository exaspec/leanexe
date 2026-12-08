module

public import Library.Numerics.Integration.Adaptive.Program
public import Library.Numerics.Integration.Simpson.Poly

@[expose] public section

/-!
Soundness of the adaptive cover.  `simpsonCell_sound` encloses the integral of the polynomial over
one cell by Simpson's rule, from `simpson_remainder` with the program's certificate.  `Covers`
is the march's invariant: `a ≤ t ≤ b`, a finished march has `t = b`, and an accepted `sum`
contains `∫ₐᵗ p`.  Accepting any cell `[t, y]` with `t < y ≤ b` and an accepted interval keeps it
(`accept_covers`), and so does any change of the proposed length `h` (`keep_covers`), so it holds
whatever cells the march's rule chooses (`marchStep_covers`, `march_covers`).  The cell
that closes the cover after the budget adds `∫ₜᵇ p`, so an accepted or inconclusive result
encloses `∫ₐᵇ p` (`integrateAdaptive_sound`), and status 0 adds that the width is at most the
tolerance (`integrateAdaptive_success`).
-/

namespace Library.Numerics.Integration.Adaptive

open Library.Numerics.Bounds Library.Numerics.Interval Library.Numerics.LinearAlgebra.Interval
open Library.Numerics.Polynomial Library.Numerics.Integration.Simpson
open Library.Numerics.LinearAlgebra.Interval.Contraction (widen_contains)
open CodeLib.IEEE64 (value Finite)
open MeasureTheory

/-! ### One cell -/

/-- An accepted `simpsonCell c x y` of finite `x ≤ y` contains `∫ₓʸ p`. -/
theorem simpsonCell_sound {c : Array Float} (hs : c.size ≤ 4096)
    (hf : ∀ i < c.size, Finite c[i]!.toBits) {x y : Float} (fx : Finite x.toBits)
    (fy : Finite y.toBits) (hxy : value x.toBits ≤ value y.toBits)
    (h : (simpsonCell c x y).status = 0) :
    Contains (simpsonCell c x y) (∫ t in (value x.toBits)..(value y.toBits), (poly c).eval t) := by
  have hcs : c.size < 2 ^ 64 := by omega
  unfold simpsonCell at h ⊢
  simp only at h ⊢
  split_ifs at h ⊢ with hc
  · simp only [Bool.and_eq_true, beq_iff_eq] at hc
    obtain ⟨⟨⟨⟨sP, sQ⟩, sS⟩, sD⟩, sR⟩ := hc
    set P := hornerI c ⟨0, x, x⟩
    set Q := hornerI c (midI x y)
    set S := hornerI c ⟨0, y, y⟩
    set D := d4Bound c x y
    have cP : Contains P ((poly c).eval (value x.toBits)) :=
      hornerI_encloses c _ hcs (fun _ => point_contains fx) sP
    have cQ : Contains Q ((poly c).eval ((value x.toBits + value y.toBits) / 2)) :=
      hornerI_encloses c _ hcs (fun s => midI_contains fx fy s) sQ
    have cS : Contains S ((poly c).eval (value y.toBits)) :=
      hornerI_encloses c _ hcs (fun _ => point_contains fy) sS
    obtain ⟨fD, D0, bD⟩ := d4Bound_ge hs hf fx fy hxy sD
    obtain ⟨fR, lR⟩ := cellError_lower sR hxy D0
    have hw := (add_sound h).1
    obtain ⟨sW, sV, hm⟩ := mul_sound hw
    have cW := Library.Numerics.Integration.cellWidth_contains fx fy sW
    have cV := cellValue_contains sV ⟨rfl, cP.2.1, cP.2.2.1, cP.2.2.2.1, cP.2.2.2.2⟩
      ⟨rfl, cQ.2.1, cQ.2.2.1, cQ.2.2.2.1, cQ.2.2.2.2⟩ ⟨rfl, cS.2.1, cS.2.2.1, cS.2.2.2.1, cS.2.2.2.2⟩
    have cR := hm _ _ cW cV
    have hrem := simpson_remainder (f := fun t => (poly c).eval t) hxy
      (poly_smooth4 c fun t ht => bD t ⟨ht.1.le, ht.2.le⟩)
    refine widen_contains h fR cR ?_
    rw [show (value y.toBits - value x.toBits) *
        (((poly c).eval (value x.toBits) + 4 * (poly c).eval ((value x.toBits + value y.toBits) / 2) +
          (poly c).eval (value y.toBits)) / 6) =
        rule (fun t => (poly c).eval t) (value x.toBits) (value y.toBits) by
      simp only [rule]; ring]
    exact hrem.trans lR
  · simp at h

/-! ### The march -/

/-- The invariant of the march `(done, t, h, sum)` over `[a, b]`. -/
def Covers (c : Array Float) (a b : Float) (m : UInt64 × Float × Float × Interval) : Prop :=
  Finite m.2.1.toBits ∧ value a.toBits ≤ value m.2.1.toBits ∧ value m.2.1.toBits ≤ value b.toBits ∧
    (m.1 ≠ 0 → m.1 = 1 ∧ value m.2.1.toBits = value b.toBits) ∧
    (m.2.2.2.status = 0 →
      Contains m.2.2.2 (∫ s in (value a.toBits)..(value m.2.1.toBits), (poly c).eval s))

/-- Accepting a cell `[t, y]` with `t < y ≤ b` and an accepted interval keeps the invariant, for any
new proposed length. -/
theorem accept_covers {c : Array Float} (hs : c.size ≤ 4096)
    (hf : ∀ i < c.size, Finite c[i]!.toBits) {a b : Float} (fb : Finite b.toBits)
    {m : UInt64 × Float × Float × Interval} (hm : Covers c a b m) {y : Float}
    (fy : Finite y.toBits) (hty : value m.2.1.toBits < value y.toBits)
    (hyb : value y.toBits ≤ value b.toBits) (h' : Float) :
    Covers c a b (if y == b then 1 else 0, y, h', add m.2.2.2 (simpsonCell c m.2.1 y)) := by
  obtain ⟨ft, at0, tb, -, hsum⟩ := hm
  refine ⟨fy, by linarith, hyb, fun hd => ?_, fun hs0 => ?_⟩
  · by_cases e : (y == b) = true
    · exact ⟨by simp [e], (LeanExe.ProofKit.F64UpperWord.float_beq_iff _ _ fy fb).mp e⟩
    · simp [e] at hd
  · obtain ⟨s1, s2, ha⟩ := add_sound hs0
    have ce := simpsonCell_sound hs hf ft fy hty.le s2
    have hint : ∀ u v : ℝ, IntervalIntegrable (fun s => (poly c).eval s) volume u v :=
      fun u v => (Polynomial.continuous _).intervalIntegrable u v
    have := ha _ _ (hsum s1) ce
    rwa [intervalIntegral.integral_add_adjacent_intervals (hint _ _) (hint _ _)] at this

/-- Keeping `t` and `sum` keeps the invariant, for any new proposed length. -/
theorem keep_covers {c : Array Float} {a b : Float} {m : UInt64 × Float × Float × Interval}
    (hm : Covers c a b m) (h' : Float) : Covers c a b (0, m.2.1, h', m.2.2.2) := by
  obtain ⟨ft, at0, tb, -, hsum⟩ := hm
  exact ⟨ft, at0, tb, fun hd => absurd rfl hd, hsum⟩

theorem marchStep_covers {c : Array Float} (hs : c.size ≤ 4096)
    (hf : ∀ i < c.size, Finite c[i]!.toBits) {a b tol : Float} (fb : Finite b.toBits)
    {fuel : UInt64} {m : UInt64 × Float × Float × Interval} (hm : Covers c a b m) :
    Covers c a b (marchStep c a b tol fuel m) := by
  unfold marchStep
  by_cases h0 : (m.1 == 0 && m.2.2.2.status == 0) = true
  · rw [ite_eq_left h0]
    simp only
    generalize (if m.2.1 + m.2.2.1 < b then m.2.1 + m.2.2.1 else b) = y
    by_cases hg : (finite y && decide (m.2.1 < y) && decide (y ≤ b)) = true
    · rw [ite_eq_left hg]
      simp only [Bool.and_eq_true] at hg
      obtain ⟨⟨fy, lt⟩, le⟩ := hg
      rw [finite_iff] at fy
      have lt' := (LeanExe.ProofKit.F64UpperWord.float_lt_iff _ _ hm.1 fy).mp (by simpa using lt)
      have le' := (Library.Numerics.Integration.float_le_of fy fb).mp le
      split
      · exact accept_covers hs hf fb hm fy lt' le' _
      · split
        · exact accept_covers hs hf fb hm fy lt' le' _
        · exact keep_covers hm _
    · rw [ite_eq_right hg]
      exact keep_covers hm _
  · rw [ite_eq_right h0]
    exact hm

theorem march_covers {c : Array Float} (hs : c.size ≤ 4096)
    (hf : ∀ i < c.size, Finite c[i]!.toBits) {a b tol : Float} (fa : Finite a.toBits)
    (fb : Finite b.toBits) (hab : value a.toBits ≤ value b.toBits) (fuel : UInt64) :
    Covers c a b (march c a b tol fuel) := by
  unfold march
  refine LeanExe.Dialect.loop_induction (fun _ m => Covers c a b m) ?_
    (fun k m _ ih => marchStep_covers hs hf fb ih)
  refine ⟨fa, le_rfl, hab, fun hd => ?_, fun _ => ?_⟩
  · by_cases e : (a == b) = true
    · exact ⟨by simp [e], (LeanExe.ProofKit.F64UpperWord.float_beq_iff _ _ fa fb).mp e⟩
    · simp [e] at hd
  · simp only [intervalIntegral.integral_same]
    exact ⟨rfl, zero_lit_value.1, zero_lit_value.1, zero_lit_value.2.le, zero_lit_value.2.ge⟩

/-! ### The result -/

/-- Valid input: finite `a ≤ b`, a finite tolerance that is not negative, at most `2^12` finite
coefficients, and a budget of at most `2^20` steps. -/
def ValidAdaptive (c : Array Float) (a b tol : Float) (fuel : UInt64) : Prop :=
  Finite a.toBits ∧ Finite b.toBits ∧ value a.toBits ≤ value b.toBits ∧ Finite tol.toBits ∧
    0 ≤ value tol.toBits ∧ (∀ i < c.size, Finite c[i]!.toBits) ∧ c.size ≤ 4096 ∧
    fuel.toNat ≤ 2 ^ 20

theorem validAdaptive_iff {c : Array Float} {a b tol : Float} {fuel : UInt64}
    (hc : c.size < 2 ^ 64) :
    validAdaptive c a b tol fuel = true ↔ ValidAdaptive c a b tol fuel := by
  unfold validAdaptive ValidAdaptive
  simp only [Bool.and_eq_true]
  constructor
  · rintro ⟨⟨⟨⟨⟨⟨⟨fa, fb⟩, le⟩, ft⟩, t0⟩, cf⟩, cs⟩, fu⟩
    rw [finite_iff] at fa fb ft
    refine ⟨fa, fb, (Library.Numerics.Integration.float_le_of fa fb).mp le, ft,
      ?_, (Library.Numerics.Integration.coeffsFinite_iff hc).mp cf, ?_, ?_⟩
    · have := (Library.Numerics.Integration.float_le_of zero_lit_value.1 ft).mp t0
      rwa [zero_lit_value.2] at this
    · rw [decide_eq_true_eq, UInt64.le_iff_toNat_le, toNat_toUInt64 hc] at cs; simpa using cs
    · rw [decide_eq_true_eq, UInt64.le_iff_toNat_le] at fu; simpa using fu
  · rintro ⟨fa, fb, le, ft, t0, cf, cs, fu⟩
    refine ⟨⟨⟨⟨⟨⟨⟨(finite_iff _).mpr fa, (finite_iff _).mpr fb⟩,
      (Library.Numerics.Integration.float_le_of fa fb).mpr le⟩, (finite_iff _).mpr ft⟩, ?_⟩,
      (Library.Numerics.Integration.coeffsFinite_iff hc).mpr cf⟩, ?_⟩, ?_⟩
    · exact (Library.Numerics.Integration.float_le_of zero_lit_value.1 ft).mpr
        (by rw [zero_lit_value.2]; exact t0)
    · rw [decide_eq_true_eq, UInt64.le_iff_toNat_le, toNat_toUInt64 hc]; simpa using cs
    · rw [decide_eq_true_eq, UInt64.le_iff_toNat_le]; simpa using fu

/-- The interval of `∫ₐᵇ p` before the status: the march's sum, closed by the cell `[t, b]` when the
march did not reach `b`. -/
abbrev closing (c : Array Float) (a b tol : Float) (fuel : UInt64) : Interval :=
  if (march c a b tol fuel).1 == 1 then (march c a b tol fuel).2.2.2
  else add (march c a b tol fuel).2.2.2 (simpsonCell c (march c a b tol fuel).2.1 b)

theorem integrateAdaptive_eq (c : Array Float) (a b tol : Float) (fuel : UInt64) :
    integrateAdaptive c a b tol fuel =
      if validAdaptive c a b tol fuel then
        if (closing c a b tol fuel).status == 0 then
          if (outSub true (closing c a b tol fuel).hi (closing c a b tol fuel).lo).status == 0 &&
              (outSub true (closing c a b tol fuel).hi (closing c a b tol fuel).lo).value ≤ tol then
            closing c a b tol fuel
          else ⟨2, (closing c a b tol fuel).lo, (closing c a b tol fuel).hi⟩
        else ⟨1, 0.0, 0.0⟩
      else ⟨3, 0.0, 0.0⟩ := rfl

/-- On valid input, an accepted closing interval contains `∫ₐᵇ p`. -/
theorem closing_sound {c : Array Float} {a b tol : Float} {fuel : UInt64}
    (hV : ValidAdaptive c a b tol fuel) (h : (closing c a b tol fuel).status = 0) :
    Contains (closing c a b tol fuel)
      (∫ s in (value a.toBits)..(value b.toBits), (poly c).eval s) := by
  obtain ⟨fa, fb, hab, -, -, hf, hs, -⟩ := hV
  obtain ⟨ft, at0, tb, hd, hsum⟩ := march_covers (tol := tol) hs hf fa fb hab fuel
  unfold closing at h ⊢
  split_ifs at h ⊢ with e
  · have e' : (march c a b tol fuel).1 = 1 := by simpa using e
    obtain ⟨-, tB⟩ := hd (by rw [e']; decide)
    have := hsum h
    rwa [tB] at this
  · obtain ⟨s1, s2, ha⟩ := add_sound h
    have ce := simpsonCell_sound hs hf ft fb tb s2
    have hint : ∀ u v : ℝ, IntervalIntegrable (fun s => (poly c).eval s) volume u v :=
      fun u v => (Polynomial.continuous _).intervalIntegrable u v
    have := ha _ _ (hsum s1) ce
    rwa [intervalIntegral.integral_add_adjacent_intervals (hint _ _) (hint _ _)] at this

/-- The status of `integrateAdaptive` is 0, 1, 2, or 3, and 3 exactly for invalid input. -/
theorem integrateAdaptive_status {c : Array Float} {a b tol : Float} {fuel : UInt64}
    (hc : c.size < 2 ^ 64) :
    ((integrateAdaptive c a b tol fuel).status = 0 ∨ (integrateAdaptive c a b tol fuel).status = 1 ∨
      (integrateAdaptive c a b tol fuel).status = 2 ∨
      (integrateAdaptive c a b tol fuel).status = 3) ∧
    ((integrateAdaptive c a b tol fuel).status = 3 ↔ ¬ValidAdaptive c a b tol fuel) := by
  rw [integrateAdaptive_eq]
  by_cases hv : validAdaptive c a b tol fuel = true
  · have hV := (validAdaptive_iff hc).mp hv
    rw [ite_eq_left hv]
    split_ifs with h1 h2
    · simp only [beq_iff_eq] at h1
      simp [h1, hV]
    · simp [hV]
    · simp [hV]
  · rw [ite_eq_right hv]
    have : ¬ValidAdaptive c a b tol fuel := fun hV => hv ((validAdaptive_iff hc).mpr hV)
    simp [this]

/-- **Soundness.**  A result with status 0 or 2 comes from valid input and has finite ordered ends
that enclose `∫ₐᵇ p`. -/
theorem integrateAdaptive_sound {c : Array Float} {a b tol : Float} {fuel : UInt64}
    (hc : c.size < 2 ^ 64)
    (h : (integrateAdaptive c a b tol fuel).status = 0 ∨
      (integrateAdaptive c a b tol fuel).status = 2) :
    ValidAdaptive c a b tol fuel ∧ Finite (integrateAdaptive c a b tol fuel).lo.toBits ∧
      Finite (integrateAdaptive c a b tol fuel).hi.toBits ∧
      value (integrateAdaptive c a b tol fuel).lo.toBits ≤
        ∫ s in (value a.toBits)..(value b.toBits), (poly c).eval s ∧
      ∫ s in (value a.toBits)..(value b.toBits), (poly c).eval s ≤
        value (integrateAdaptive c a b tol fuel).hi.toBits := by
  rw [integrateAdaptive_eq] at h ⊢
  split_ifs at h ⊢ with hv h1 h2
  · have hV := (validAdaptive_iff hc).mp hv
    obtain ⟨-, f1, f2, l, u⟩ := closing_sound hV (by simpa using h1)
    exact ⟨hV, f1, f2, l, u⟩
  · have hV := (validAdaptive_iff hc).mp hv
    obtain ⟨-, f1, f2, l, u⟩ := closing_sound hV (by simpa using h1)
    exact ⟨hV, f1, f2, l, u⟩
  · simp at h
  · simp at h

/-- **Success.**  A result with status 0 has a width at most the tolerance. -/
theorem integrateAdaptive_success {c : Array Float} {a b tol : Float} {fuel : UInt64}
    (hc : c.size < 2 ^ 64) (h : (integrateAdaptive c a b tol fuel).status = 0) :
    value (integrateAdaptive c a b tol fuel).hi.toBits -
      value (integrateAdaptive c a b tol fuel).lo.toBits ≤ value tol.toBits := by
  rw [integrateAdaptive_eq] at h ⊢
  split_ifs at h ⊢ with hv h1 h2
  · simp only [Bool.and_eq_true, beq_iff_eq] at h2
    obtain ⟨ws, wl⟩ := h2
    have hV := (validAdaptive_iff hc).mp hv
    obtain ⟨-, f1, f2, -, -⟩ := closing_sound hV (by simpa using h1)
    obtain ⟨fw, lw⟩ := Library.Numerics.Integration.outSub_up ws
    have := (Library.Numerics.Integration.float_le_of fw hV.2.2.2.1).mp (by simpa using wl)
    exact lw.trans this
  · simp at h
  · simp at h
  · simp at h

end Library.Numerics.Integration.Adaptive
