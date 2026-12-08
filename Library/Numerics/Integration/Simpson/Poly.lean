module

public import Library.Numerics.Integration.Simpson.Proof
public import Library.Numerics.Integration.Poly
public import Library.Numerics.Reductions.Binary64
public import Mathlib.Analysis.Calculus.Deriv.Polynomial

@[expose] public section

/-!
Simpson's rule for a polynomial integrand with discharged premises.  The fourth derivative of
`p(x) = Σₖ c[k] xᵏ` has the coefficients `d4coeff c k = c[k + 4] (k + 4)(k + 3)(k + 2)(k + 1)`
(`poly_iterate_eval`, `d4_eval`), and `hornerD4` runs the interval Horner rule on intervals of
these coefficients, the products of `c[k + 4]` with the exact binary64 value of
`(k + 1)(k + 2)(k + 3)(k + 4)` (`rise4_value`), so it encloses `p⁗(t)` for every `t` of its operand
(`hornerD4_encloses`) by the polynomial library's Horner sequence `hseq`.  The upper end of
`d4Bound c x y`, its absolute value, bounds `|p⁗|` on the cell (`d4Bound_ge`), and Mathlib's
`Polynomial.hasDerivAt` gives `Smooth4` with that bound (`poly_smooth4`).  `midI x y` encloses the
exact midpoint (`midI_contains`), so `hornerI` on it encloses `p` there, and `hornerI` on a point
encloses `p` at the point.  The arrays that `simpsonPolynomial` builds therefore satisfy
`SimpsonBounds` for `p` and are valid input, and `integrateSimpson_sound` gives
`simpsonPolynomial_sound` with no premise on the integrand.
-/

namespace Library.Numerics.Integration.Simpson

open Library.Numerics.Bounds Library.Numerics.Interval Library.Numerics.LinearAlgebra.Interval
open Library.Numerics.Polynomial
open CodeLib.IEEE64 (value Finite)
open MeasureTheory

/-! ### The fourth derivative of a polynomial -/

/-- The coefficient of `xᵏ` in the fourth derivative of `Σᵢ c[i] xⁱ`. -/
noncomputable def d4coeff (c : Array Float) (k : ℕ) : ℝ :=
  value c[k + 4]!.toBits * ((k + 4).descFactorial 4 : ℝ)

theorem poly_iterate_eval (c : Array Float) (j : ℕ) (t : ℝ) :
    (Polynomial.derivative^[j] (poly c)).eval t =
      ∑ i ∈ Finset.range c.size, coeffs c i * (i.descFactorial j : ℝ) * t ^ (i - j) := by
  unfold poly
  rw [Polynomial.iterate_derivative_sum, Polynomial.eval_finsetSum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Polynomial.iterate_derivative_C_mul, Polynomial.iterate_derivative_X_pow_eq_smul]
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_smul, Polynomial.eval_pow,
    Polynomial.eval_X, smul_eq_mul]
  ring

theorem d4_eval (c : Array Float) (hc : 4 < c.size) (t : ℝ) :
    (Polynomial.derivative^[4] (poly c)).eval t =
      hseq (d4coeff c) (c.size - 5) t (c.size - 5) := by
  obtain ⟨m, hm⟩ : ∃ m, c.size = m + 5 := ⟨c.size - 5, by omega⟩
  rw [poly_iterate_eval, hseq_full, hm, Nat.add_sub_cancel,
    show m + 5 = 4 + (m + 1) by omega, Finset.sum_range_add]
  have h0 : ∑ x ∈ Finset.range 4, coeffs c x * (x.descFactorial 4 : ℝ) * t ^ (x - 4) = 0 :=
    Finset.sum_eq_zero fun x hx => by
      rw [Nat.descFactorial_eq_zero_iff_lt.mpr (Finset.mem_range.mp hx)]
      simp
  rw [h0, zero_add]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [d4coeff, coeffs]
  rw [show 4 + k - 4 = k by omega, show 4 + k = k + 4 by omega]

theorem d4_eval_small (c : Array Float) (hc : c.size ≤ 4) (t : ℝ) :
    (Polynomial.derivative^[4] (poly c)).eval t = 0 := by
  rw [poly_iterate_eval]
  refine Finset.sum_eq_zero fun x hx => ?_
  rw [Nat.descFactorial_eq_zero_iff_lt.mpr (by have := Finset.mem_range.mp hx; omega)]
  simp

/-- `f` with derivatives `p', p'', p'''` and `p⁗` of a polynomial `p` meets `Smooth4` on every
cell where `|p⁗| ≤ M`. -/
theorem poly_smooth4 (c : Array Float) {x y M : ℝ}
    (hM : ∀ t ∈ Set.Ioo x y, |(Polynomial.derivative^[4] (poly c)).eval t| ≤ M) :
    Smooth4 (fun t => (poly c).eval t) x y M := by
  set p := poly c
  refine ⟨fun t => (Polynomial.derivative p).eval t,
    fun t => (Polynomial.derivative (Polynomial.derivative p)).eval t,
    fun t => (Polynomial.derivative (Polynomial.derivative (Polynomial.derivative p))).eval t,
    fun t => (Polynomial.derivative^[4] p).eval t, p.continuous.continuousOn,
    (Polynomial.derivative p).continuous.continuousOn,
    (Polynomial.derivative (Polynomial.derivative p)).continuous.continuousOn, fun t ht =>
      ⟨p.hasDerivAt t, (Polynomial.derivative p).hasDerivAt t,
        (Polynomial.derivative (Polynomial.derivative p)).hasDerivAt t,
        (Polynomial.derivative (Polynomial.derivative (Polynomial.derivative p))).hasDerivAt t,
        hM t ht⟩⟩

/-! ### The interval of the fourth derivative -/

theorem toNat_mul_of_lt {a b : UInt64} (h : a.toNat * b.toNat < 2 ^ 64) :
    (a * b).toNat = a.toNat * b.toNat := by
  rw [UInt64.toNat_mul, Nat.mod_eq_of_lt h]

theorem toNat_add_of_lt {a b : UInt64} (h : a.toNat + b.toNat < 2 ^ 64) :
    (a + b).toNat = a.toNat + b.toNat := by
  rw [UInt64.toNat_add, Nat.mod_eq_of_lt h]

/-- `rise4 k` is finite with the value `(k + 4)(k + 3)(k + 2)(k + 1)` for `k < 2^12`. -/
theorem rise4_value {k : UInt64} (hk : k.toNat < 2 ^ 12) :
    Finite (rise4 k).toBits ∧ value (rise4 k).toBits = ((k.toNat + 4).descFactorial 4 : ℝ) := by
  have a1 : (k + 1).toNat = k.toNat + 1 := toNat_add_of_lt (by simp; omega)
  have a2 : (k + 2).toNat = k.toNat + 2 := toNat_add_of_lt (by simp; omega)
  have a3 : (k + 3).toNat = k.toNat + 3 := toNat_add_of_lt (by simp; omega)
  have a4 : (k + 4).toNat = k.toNat + 4 := toNat_add_of_lt (by simp; omega)
  have b4 : k.toNat + 4 ≤ 4100 := by omega
  have p1 : (k.toNat + 1) * (k.toNat + 2) ≤ 4100 * 4100 := Nat.mul_le_mul (by omega) (by omega)
  have p2 : (k.toNat + 1) * (k.toNat + 2) * (k.toNat + 3) ≤ 4100 * 4100 * 4100 :=
    Nat.mul_le_mul p1 (by omega)
  have p3 : (k.toNat + 1) * (k.toNat + 2) * (k.toNat + 3) * (k.toNat + 4) ≤
      4100 * 4100 * 4100 * 4100 := Nat.mul_le_mul p2 b4
  have m1 : ((k + 1) * (k + 2)).toNat = (k.toNat + 1) * (k.toNat + 2) := by
    rw [toNat_mul_of_lt (by rw [a1, a2]; omega), a1, a2]
  have m2 : ((k + 1) * (k + 2) * (k + 3)).toNat = (k.toNat + 1) * (k.toNat + 2) * (k.toNat + 3) := by
    rw [toNat_mul_of_lt (by rw [m1, a3]; omega), m1, a3]
  have m3 : ((k + 1) * (k + 2) * (k + 3) * (k + 4)).toNat =
      (k.toNat + 1) * (k.toNat + 2) * (k.toNat + 3) * (k.toNat + 4) := by
    rw [toNat_mul_of_lt (by rw [m2, a4]; omega), m2, a4]
  obtain ⟨f, e⟩ := Library.Numerics.Reductions.Binary64.toFloat_exact
    ((k + 1) * (k + 2) * (k + 3) * (k + 4)) (by rw [m3]; omega)
  unfold rise4
  refine ⟨f, ?_⟩
  rw [sub_eq_zero.mp (abs_nonpos_iff.mp e), m3]
  have hd : (k.toNat + 4).descFactorial 4 =
      (k.toNat + 1) * (k.toNat + 2) * (k.toNat + 3) * (k.toNat + 4) := by
    simp [Nat.descFactorial]
    ring
  rw [hd]

/-- The interval of a coefficient of the fourth derivative encloses it. -/
theorem coeffI_encloses {c : Array Float} (hs : c.size ≤ 4096)
    (hf : ∀ i < c.size, Finite c[i]!.toBits) {j : UInt64} (hj : j.toNat + 4 < c.size) :
    Encloses (mul ⟨0, c[(j + 4).toNat]!, c[(j + 4).toNat]!⟩ ⟨0, rise4 j, rise4 j⟩)
      (d4coeff c j.toNat) := by
  have e4 : (j + 4).toNat = j.toNat + 4 := toNat_add_of_lt (by simp; omega)
  rw [e4]
  obtain ⟨fr, vr⟩ := rise4_value (k := j) (by omega)
  have hc := point_contains (hf (j.toNat + 4) hj)
  have hr := point_contains fr
  rw [vr] at hr
  exact encloses_mul (fun _ => hc) (fun _ => hr)

theorem hornerD4_encloses (c : Array Float) (X : Interval) (hs : c.size ≤ 4096)
    (hf : ∀ i < c.size, Finite c[i]!.toBits) {t : ℝ} (ht : Encloses X t) :
    Encloses (hornerD4 c X) ((Polynomial.derivative^[4] (poly c)).eval t) := by
  have hn : c.size.toUInt64.toNat = c.size := toNat_toUInt64 (by omega)
  unfold hornerD4
  by_cases h4 : c.size.toUInt64 ≤ 4
  · rw [ite_eq_left h4, d4_eval_small c (by rw [UInt64.le_iff_toNat_le, hn] at h4; simpa using h4)]
    intro _
    exact ⟨rfl, zero_lit_value.1, zero_lit_value.1, zero_lit_value.2.le, zero_lit_value.2.ge⟩
  · rw [ite_eq_right h4]
    have hc4 : 4 < c.size := by
      rw [UInt64.le_iff_toNat_le, hn] at h4; simp at h4; omega
    simp only
    set m := c.size.toUInt64 - 4 with hm
    have mt : m.toNat = c.size - 4 := by
      rw [hm, UInt64.toNat_sub_of_le _ _ (by rw [UInt64.le_iff_toNat_le, hn]; simp; omega), hn]
      simp
    have m1 : (m - 1).toNat = c.size - 5 := by
      rw [UInt64.toNat_sub_of_le _ _ (by rw [UInt64.le_iff_toNat_le, mt]; simp; omega), mt]
      simp
      omega
    rw [d4_eval c hc4]
    have key := LeanExe.Dialect.loop_induction (n := m - 1)
      (init := mul ⟨0, c[(m - 1 + 4).toNat]!, c[(m - 1 + 4).toNat]!⟩
        ⟨0, rise4 (m - 1), rise4 (m - 1)⟩)
      (f := fun i p => add (mul X p)
        (mul ⟨0, c[(m - 2 - i + 4).toNat]!, c[(m - 2 - i + 4).toNat]!⟩
          ⟨0, rise4 (m - 2 - i), rise4 (m - 2 - i)⟩))
      (fun k s => Encloses s (hseq (d4coeff c) (c.size - 5) t k))
      (by
        rw [hseq_zero]
        have := coeffI_encloses hs hf (j := m - 1) (by rw [m1]; omega)
        rwa [m1] at this)
      (fun k s hk ih => by
        rw [m1] at hk
        rw [hseq_succ _ _ _ hk]
        have hi : (m - 2 - UInt64.ofNat k).toNat = c.size - 5 - 1 - k := by
          have h2 : (m - 2).toNat = c.size - 6 := by
            rw [UInt64.toNat_sub_of_le _ _ (by rw [UInt64.le_iff_toNat_le, mt]; simp; omega), mt]
            simp
            omega
          rw [UInt64.toNat_sub_of_le _ _ (by
            rw [UInt64.le_iff_toNat_le, h2, ofNat_toNat (by omega)]; omega), h2,
            ofNat_toNat (by omega)]
          omega
        have := coeffI_encloses hs hf (j := m - 2 - UInt64.ofNat k) (by rw [hi]; omega)
        rw [hi] at this
        exact encloses_add (encloses_mul ht ih) this)
    rw [m1] at key
    exact key

/-! ### The cells -/

theorem half_contains : Contains ⟨0, 0.5, 0.5⟩ (1 / 2) := by
  have := point_contains half_value.1
  rwa [half_value.2] at this

/-- An accepted `midI x y` contains the exact midpoint. -/
theorem midI_contains {x y : Float} (hx : Finite x.toBits) (hy : Finite y.toBits)
    (h : (midI x y).status = 0) :
    Contains (midI x y) ((value x.toBits + value y.toBits) / 2) := by
  unfold midI at h ⊢
  obtain ⟨s1, -, hm⟩ := mul_sound h
  obtain ⟨-, -, ha⟩ := add_sound s1
  have := hm _ _ (ha _ _ (point_contains hx) (point_contains hy)) half_contains
  rwa [mul_one_div] at this

/-- The upper end of an accepted `d4Bound c x y` is finite, not negative, and at least `|p⁗(t)|`
for every `t` of the cell. -/
theorem d4Bound_ge {c : Array Float} (hs : c.size ≤ 4096) (hf : ∀ i < c.size, Finite c[i]!.toBits)
    {x y : Float} (hx : Finite x.toBits) (hy : Finite y.toBits)
    (hxy : value x.toBits ≤ value y.toBits) (h : (d4Bound c x y).status = 0) :
    Finite (d4Bound c x y).hi.toBits ∧ 0 ≤ value (d4Bound c x y).hi.toBits ∧
      ∀ t ∈ Set.Icc (value x.toBits) (value y.toBits),
        |(Polynomial.derivative^[4] (poly c)).eval t| ≤ value (d4Bound c x y).hi.toBits := by
  unfold d4Bound at h ⊢
  obtain ⟨sQ, hQ⟩ := abs_sound h
  have hc : ∀ t ∈ Set.Icc (value x.toBits) (value y.toBits),
      Contains (abs (hornerD4 c ⟨0, x, y⟩)) |(Polynomial.derivative^[4] (poly c)).eval t| :=
    fun t ht => hQ _ (hornerD4_encloses c _ hs hf (t := t) (fun _ => ⟨rfl, hx, hy, ht.1, ht.2⟩) sQ)
  have h0 := hc _ ⟨le_rfl, hxy⟩
  exact ⟨h0.2.2.1, (abs_nonneg _).trans h0.2.2.2.2, fun t ht => (hc t ht).2.2.2.2⟩

/-! ### The program -/

/-- Valid input of `simpsonPolynomial`: a mesh of `[a, b]` and at most `2^12` finite
coefficients. -/
def ValidPolySimpson (c xs : Array Float) (a b : Float) : Prop :=
  ValidNodes xs a b ∧ (∀ i < c.size, Finite c[i]!.toBits) ∧ c.size ≤ 4096

theorem validPolySimpson_iff {c xs : Array Float} {a b : Float} (hc : c.size < 2 ^ 64)
    (h1 : xs.size < 2 ^ 64) :
    (validNodes xs a b && coeffsFinite c && c.size.toUInt64 ≤ 4096) = true ↔
      ValidPolySimpson c xs a b := by
  rw [Bool.and_eq_true, Library.Numerics.Integration.validPoly_iff hc h1, decide_eq_true_eq,
    UInt64.le_iff_toNat_le, toNat_toUInt64 hc]
  simp only [ValidPolySimpson, Library.Numerics.Integration.ValidPoly]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨h1, h2, by simpa using h3⟩
  · rintro ⟨h1, h2, h3⟩; exact ⟨⟨h1, h2⟩, by simpa using h3⟩

/-- The arrays of the polynomial's intervals at the points, on the midpoints, and of the bounds. -/
abbrev pvLo (c xs : Array Float) (n : UInt64) : Array Float :=
  LeanExe.build (n + 1) fun i => (hornerI c ⟨0, xs[i.toNat]!, xs[i.toNat]!⟩).lo

abbrev pvHi (c xs : Array Float) (n : UInt64) : Array Float :=
  LeanExe.build (n + 1) fun i => (hornerI c ⟨0, xs[i.toNat]!, xs[i.toNat]!⟩).hi

abbrev pmLo (c xs : Array Float) (n : UInt64) : Array Float :=
  LeanExe.build n fun i => (hornerI c (midI xs[i.toNat]! xs[(i + 1).toNat]!)).lo

abbrev pmHi (c xs : Array Float) (n : UInt64) : Array Float :=
  LeanExe.build n fun i => (hornerI c (midI xs[i.toNat]! xs[(i + 1).toNat]!)).hi

abbrev pd (c xs : Array Float) (n : UInt64) : Array Float :=
  LeanExe.build n fun i => (d4Bound c xs[i.toNat]! xs[(i + 1).toNat]!).hi

theorem simpsonPolynomial_eq (c xs : Array Float) (a b : Float) :
    simpsonPolynomial c xs a b =
      if validNodes xs a b && coeffsFinite c && c.size.toUInt64 ≤ 4096 then
        if polyOk c xs (xs.size.toUInt64 - 1) then
          integrateSimpson xs (pvLo c xs (xs.size.toUInt64 - 1)) (pvHi c xs (xs.size.toUInt64 - 1))
            (pmLo c xs (xs.size.toUInt64 - 1)) (pmHi c xs (xs.size.toUInt64 - 1))
            (pd c xs (xs.size.toUInt64 - 1)) a b
        else ⟨1, 0.0, 0.0⟩
      else ⟨3, 0.0, 0.0⟩ := rfl

theorem polyOk_iff {c xs : Array Float} {n : UInt64} (hn : n.toNat + 1 < 2 ^ 64) :
    polyOk c xs n = true ↔
      (∀ k < n.toNat + 1, (hornerI c ⟨0, xs[k]!, xs[k]!⟩).status = 0) ∧
      ∀ k < n.toNat, (hornerI c (midI xs[k]! xs[k + 1]!)).status = 0 ∧
        (d4Bound c xs[k]! xs[k + 1]!).status = 0 := by
  unfold polyOk
  have e : (n + 1).toNat = n.toNat + 1 := toNat_add_of_lt (by simpa using hn)
  rw [Bool.and_eq_true, LeanExe.Dialect.loop_and_iff, LeanExe.Dialect.loop_and_iff, e]
  refine and_congr (forall_congr' fun k => imp_congr_right fun hk => ?_)
    (forall_congr' fun k => imp_congr_right fun hk => ?_)
  · rw [ofNat_toNat (by omega), beq_iff_eq]
  · rw [ofNat_toNat (by omega), Library.Numerics.Integration.ofNat_succ_toNat (by omega)]
    simp only [Bool.and_eq_true, beq_iff_eq]

/-- The facts of the built arrays for a mesh of `N + 1` points: their sizes and elements. -/
theorem poly_arrays (c xs : Array Float) (h1 : xs.size < 2 ^ 64) (h0 : 0 < xs.size) :
    let n := xs.size.toUInt64 - 1
    (pvLo c xs n).size = xs.size ∧ (pvHi c xs n).size = xs.size ∧
      (pmLo c xs n).size = xs.size - 1 ∧ (pmHi c xs n).size = xs.size - 1 ∧
      (pd c xs n).size = xs.size - 1 ∧ n.toNat = xs.size - 1 ∧
      (∀ k < xs.size, (pvLo c xs n)[k]! = (hornerI c ⟨0, xs[k]!, xs[k]!⟩).lo ∧
        (pvHi c xs n)[k]! = (hornerI c ⟨0, xs[k]!, xs[k]!⟩).hi) ∧
      ∀ k < xs.size - 1, (pmLo c xs n)[k]! = (hornerI c (midI xs[k]! xs[k + 1]!)).lo ∧
        (pmHi c xs n)[k]! = (hornerI c (midI xs[k]! xs[k + 1]!)).hi ∧
        (pd c xs n)[k]! = (d4Bound c xs[k]! xs[k + 1]!).hi := by
  intro n
  have hn : n.toNat = xs.size - 1 := by
    rw [UInt64.toNat_sub_of_le _ _ (by
      rw [UInt64.le_iff_toNat_le, toNat_toUInt64 h1]; simp; omega), toNat_toUInt64 h1]
    simp
  have hn1 : (n + 1).toNat = xs.size := by
    rw [toNat_add_of_lt (by simp; omega), hn]; simp; omega
  refine ⟨?_, ?_, ?_, ?_, ?_, hn, fun k hk => ?_, fun k hk => ?_⟩
  · rw [pvLo, LeanExe.Dialect.build_size, hn1]
  · rw [pvHi, LeanExe.Dialect.build_size, hn1]
  · rw [pmLo, LeanExe.Dialect.build_size, hn]
  · rw [pmHi, LeanExe.Dialect.build_size, hn]
  · rw [pd, LeanExe.Dialect.build_size, hn]
  · have hk' : k < (n + 1).toNat := by rw [hn1]; exact hk
    have e1 : (UInt64.ofNat k).toNat = k := ofNat_toNat (by omega)
    exact ⟨by rw [build_get' hk', e1], by rw [build_get' hk', e1]⟩
  · have hk' : k < n.toNat := by rw [hn]; exact hk
    have e1 : (UInt64.ofNat k).toNat = k := ofNat_toNat (by omega)
    have e2 : (UInt64.ofNat k + 1).toNat = k + 1 :=
      Library.Numerics.Integration.ofNat_succ_toNat (by omega)
    exact ⟨by rw [build_get' hk', e1, e2], by rw [build_get' hk', e1, e2],
      by rw [build_get' hk', e1, e2]⟩

/-- On valid input whose intervals are accepted, the built arrays are valid input of
`integrateSimpson` and satisfy `SimpsonBounds` for the polynomial. -/
theorem poly_certificate {c xs : Array Float} {a b : Float} (h1 : xs.size < 2 ^ 64)
    (hV : ValidPolySimpson c xs a b) (hok : polyOk c xs (xs.size.toUInt64 - 1) = true) :
    let n := xs.size.toUInt64 - 1
    ValidSimpson xs (pvLo c xs n) (pvHi c xs n) (pmLo c xs n) (pmHi c xs n) (pd c xs n) a b ∧
      SimpsonBounds (fun t => (poly c).eval t) xs (pvLo c xs n) (pvHi c xs n) (pmLo c xs n)
        (pmHi c xs n) (pd c xs n) := by
  intro n
  obtain ⟨hN, hf, hs⟩ := hV
  have h0 : 0 < xs.size := hN.1
  obtain ⟨z1, z2, z3, z4, z5, hn, gv, gm⟩ := poly_arrays c xs h1 h0
  have hcs : c.size < 2 ^ 64 := by omega
  obtain ⟨ov, om⟩ := (polyOk_iff (n := n) (by rw [hn]; omega)).mp hok
  rw [hn, Nat.sub_add_cancel h0] at ov
  rw [hn] at om
  have fx : ∀ i < xs.size, Finite xs[i]!.toBits := hN.2.2.2.1
  have mono : ∀ i, i + 1 < xs.size → node xs i ≤ node xs (i + 1) := hN.2.2.2.2.2.2
  -- the intervals at the points, on the midpoints, and of the bound
  have cv : ∀ k < xs.size, Contains (hornerI c ⟨0, xs[k]!, xs[k]!⟩) ((poly c).eval (node xs k)) :=
    fun k hk => hornerI_encloses c _ hcs (fun _ => point_contains (fx k hk)) (ov k hk)
  have cm : ∀ k < xs.size - 1,
      Contains (hornerI c (midI xs[k]! xs[k + 1]!)) ((poly c).eval (mid xs k)) := fun k hk =>
    hornerI_encloses c _ hcs (fun s => midI_contains (fx k (by omega)) (fx (k + 1) (by omega)) s)
      (om k hk).1
  have cd : ∀ k < xs.size - 1, Finite (d4Bound c xs[k]! xs[k + 1]!).hi.toBits ∧
      0 ≤ value (d4Bound c xs[k]! xs[k + 1]!).hi.toBits ∧
      ∀ t ∈ Set.Icc (node xs k) (node xs (k + 1)),
        |(Polynomial.derivative^[4] (poly c)).eval t| ≤
          value (d4Bound c xs[k]! xs[k + 1]!).hi.toBits := fun k hk =>
    d4Bound_ge hs hf (fx k (by omega)) (fx (k + 1) (by omega)) (mono k (by omega)) (om k hk).2
  refine ⟨⟨⟨by rw [z3]; omega, by rw [z4, z3], hN, fun i hi => ?_⟩, z1, z2, by rw [z5, z3],
    fun i hi => ?_, fun i hi => ?_⟩, fun i hi => ?_, fun i hi => ?_, fun i hi hlt => ?_⟩
  · rw [z3] at hi
    obtain ⟨e1, e2, -⟩ := gm i hi
    rw [e1, e2]
    obtain ⟨-, f1, f2, l1, l2⟩ := cm i hi
    exact ⟨f1, f2, l1.trans l2⟩
  · obtain ⟨e1, e2⟩ := gv i hi
    rw [e1, e2]
    obtain ⟨-, f1, f2, l1, l2⟩ := cv i hi
    exact ⟨f1, f2, l1.trans l2⟩
  · rw [z3] at hi
    obtain ⟨-, -, e3⟩ := gm i hi
    rw [e3]
    exact ⟨(cd i hi).1, (cd i hi).2.1⟩
  · obtain ⟨e1, e2⟩ := gv i hi
    rw [e1, e2]
    exact ⟨(cv i hi).2.2.2.1, (cv i hi).2.2.2.2⟩
  · rw [z3] at hi
    obtain ⟨e1, e2, -⟩ := gm i hi
    rw [e1, e2]
    exact ⟨(cm i hi).2.2.2.1, (cm i hi).2.2.2.2⟩
  · rw [z3] at hi
    obtain ⟨-, -, e3⟩ := gm i hi
    rw [e3]
    exact poly_smooth4 c fun t ht => (cd i hi).2.2 t ⟨ht.1.le, ht.2.le⟩

/-- **Soundness.**  An accepted result comes from valid input and contains `∫ₐᵇ p` for the
polynomial `p(x) = Σₖ c[k] xᵏ`. -/
theorem simpsonPolynomial_sound {c xs : Array Float} {a b : Float} (hc : c.size < 2 ^ 64)
    (h1 : xs.size < 2 ^ 64) (h : (simpsonPolynomial c xs a b).status = 0) :
    ValidPolySimpson c xs a b ∧
      Contains (simpsonPolynomial c xs a b)
        (∫ t in (value a.toBits)..(value b.toBits), (poly c).eval t) := by
  rw [simpsonPolynomial_eq] at h ⊢
  split_ifs at h ⊢ with hv hok
  · have hV := (validPolySimpson_iff hc h1).mp hv
    obtain ⟨z1, z2, z3, z4, z5, -, -, -⟩ := poly_arrays c xs h1 hV.1.1
    obtain ⟨-, hB⟩ := poly_certificate h1 hV hok
    obtain ⟨-, hs⟩ := integrateSimpson_sound h1 (by rw [z1]; exact h1) (by rw [z2]; exact h1)
      (by rw [z3]; omega) (by rw [z4]; omega) (by rw [z5]; omega) h
    exact ⟨hV, hs _ hB⟩
  · simp at h
  · simp at h

/-- The status of `simpsonPolynomial` is 0, 1, or 3, and it is 3 exactly when the input is not
`ValidPolySimpson`. -/
theorem simpsonPolynomial_status {c xs : Array Float} {a b : Float} (hc : c.size < 2 ^ 64)
    (h1 : xs.size < 2 ^ 64) :
    ((simpsonPolynomial c xs a b).status = 0 ∨ (simpsonPolynomial c xs a b).status = 1 ∨
      (simpsonPolynomial c xs a b).status = 3) ∧
    ((simpsonPolynomial c xs a b).status = 3 ↔ ¬ValidPolySimpson c xs a b) := by
  rw [simpsonPolynomial_eq]
  split_ifs with hv hok
  · have hV := (validPolySimpson_iff hc h1).mp hv
    obtain ⟨z1, z2, z3, z4, z5, -, -, -⟩ := poly_arrays c xs h1 hV.1.1
    obtain ⟨hVS, -⟩ := poly_certificate h1 hV hok
    obtain ⟨hs, h3⟩ := integrateSimpson_status (a := a) (b := b) h1 (by rw [z1]; exact h1)
      (by rw [z2]; exact h1) (by rw [z3]; omega) (by rw [z4]; omega) (by rw [z5]; omega)
    exact ⟨hs, by rw [h3]; simp [hVS, hV]⟩
  · have hV := (validPolySimpson_iff hc h1).mp hv
    simp [hV]
  · have hV : ¬ValidPolySimpson c xs a b := fun hV => hv ((validPolySimpson_iff hc h1).mpr hV)
    simp [hV]

end Library.Numerics.Integration.Simpson
