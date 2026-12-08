module

public import Library.Numerics.Integration.Accept
public import Library.Numerics.Polynomial.IntervalAccept
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

@[expose] public section

/-!
The midpoint rule with its Lipschitz remainder.  The rule samples each cell `[x, y]` at a point
`t` and takes the width times the value there.  For `f` with Lipschitz constant `M` on the cell,
`|∫ₓʸ f - (y - x) f(t)| ≤ ∫ₓʸ M |s - t| ds = M ((t - x)² + (y - t)²) / 2`
(`sample_remainder`), which is `M h² / 4` at the mathematical midpoint and `M h² / 4 + M (t - m)²`
at a sample point `t` that differs from the midpoint `m`, such as a rounded midpoint.  Summed over a
mesh, the integral lies within `Σᵢ Mᵢ ((tᵢ - xᵢ)² + (xᵢ₊₁ - tᵢ)²) / 2` of `Σᵢ hᵢ yᵢ` with each
`yᵢ` in its cell's interval of `f(tᵢ)` (`sample_mesh`), and the cells' Lipschitz bounds give the
integrability.  `integrateMidpoint` passes an upper bound of that remainder to the quadrature
contractions' `weightedSum` as its remainder.  The program computes the bound with the Bounds
library's operations, each rounded to nearest and moved one step up, so the bound is at least the
remainder (`remainderSum_lower`) and, under magnitude bounds on the inputs, at most `(1 + 2^-20)`
times it plus `N 2^-860` (`remainder_close`), which gives the distance clause
(`integrateMidpoint_near`).
-/

namespace Library.Numerics.Integration

open Library.Numerics.Bounds Library.Numerics.Interval Library.Numerics.LinearAlgebra.Interval
open Library.Numerics.LinearAlgebra.Interval.Contraction
open CodeLib.IEEE64 (value Finite)
open MeasureTheory

set_option exponentiation.threshold 4096

/-! ### One cell -/

/-- `∫ₓʸ M |s - t| ds = M ((t - x)² + (y - t)²) / 2` for `t` in `[x, y]`. -/
theorem integral_abs_sub {x y t M : ℝ} (hxt : x ≤ t) (hty : t ≤ y) :
    ∫ s in x..y, M * |s - t| = M * ((t - x) ^ 2 + (y - t) ^ 2) / 2 := by
  have hc : Continuous fun s : ℝ => M * |s - t| := by fun_prop
  rw [← intervalIntegral.integral_add_adjacent_intervals (b := t) (hc.intervalIntegrable _ _)
    (hc.intervalIntegrable _ _)]
  have e1 : ∫ s in x..t, M * |s - t| = ∫ s in x..t, M * (t - s) :=
    intervalIntegral.integral_congr fun s hs => by
      rw [Set.uIcc_of_le hxt] at hs
      rw [abs_of_nonpos (by linarith [hs.2])]
      ring
  have e2 : ∫ s in t..y, M * |s - t| = ∫ s in t..y, M * (s - t) :=
    intervalIntegral.integral_congr fun s hs => by
      rw [Set.uIcc_of_le hty] at hs
      rw [abs_of_nonneg (by linarith [hs.1])]
  rw [e1, e2, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_sub_left (fun u => u) t,
    intervalIntegral.integral_comp_sub_right (fun u => u) t, integral_id, integral_id]
  ring

/-- **The remainder of one sample.**  For `t` in `[x, y]` and `f` integrable on `[x, y]` with
`|f s - f t| ≤ M |s - t|` there, `|∫ₓʸ f - (y - x) f(t)| ≤ M ((t - x)² + (y - t)²) / 2`. -/
theorem sample_remainder {f : ℝ → ℝ} {x y t M : ℝ} (hxt : x ≤ t) (hty : t ≤ y)
    (hf : IntervalIntegrable f volume x y)
    (hL : ∀ s ∈ Set.Icc x y, |f s - f t| ≤ M * |s - t|) :
    |(∫ s in x..y, f s) - (y - x) * f t| ≤ M * ((t - x) ^ 2 + (y - t) ^ 2) / 2 := by
  have hxy : x ≤ y := hxt.trans hty
  have e : (∫ s in x..y, f s) - (y - x) * f t = ∫ s in x..y, (f s - f t) := by
    rw [intervalIntegral.integral_sub hf intervalIntegrable_const, intervalIntegral.integral_const,
      smul_eq_mul]
  rw [e, ← integral_abs_sub hxt hty]
  refine (intervalIntegral.abs_integral_le_integral_abs hxy).trans ?_
  have hc : Continuous fun s : ℝ => M * |s - t| := by fun_prop
  exact intervalIntegral.integral_mono_on hxy (hf.sub intervalIntegrable_const).abs
    (hc.intervalIntegrable _ _) hL

/-- A function with a Lipschitz bound on `[x, y]` is integrable there. -/
theorem integrable_of_lipschitz {f : ℝ → ℝ} {x y M : ℝ} (hxy : x ≤ y) (hM : 0 ≤ M)
    (hL : ∀ s ∈ Set.Icc x y, ∀ u ∈ Set.Icc x y, |f s - f u| ≤ M * |s - u|) :
    IntervalIntegrable f volume x y := by
  have hlip : LipschitzOnWith (Real.toNNReal M) f (Set.Icc x y) :=
    LipschitzOnWith.of_dist_le_mul fun s hs u hu => by
      rw [Real.dist_eq, Real.dist_eq, Real.coe_toNNReal M hM]
      exact hL s hs u hu
  refine ContinuousOn.intervalIntegrable ?_
  rw [Set.uIcc_of_le hxy]
  exact hlip.continuousOn

/-! ### A mesh -/

/-- **The sampled sum over a mesh.**  For a nondecreasing sequence `x` of `n + 1` points, sample
points `tᵢ` in the cells, and `f` with `f(tᵢ)` in `[lo i, hi i]` and the Lipschitz constant
`Mᵢ ≥ 0` on each cell of positive length, `f` is integrable over `[x 0, x n]` and its integral lies
within `Σᵢ Mᵢ ((tᵢ - xᵢ)² + (xᵢ₊₁ - tᵢ)²) / 2` of `Σᵢ (xᵢ₊₁ - xᵢ) yᵢ` for some `yᵢ` in
`[lo i, hi i]`. -/
theorem sample_mesh {f : ℝ → ℝ} {x lo hi M tv : ℕ → ℝ} {n : ℕ}
    (hx : ∀ i < n, x i ≤ x (i + 1)) (ht : ∀ i < n, x i ≤ tv i ∧ tv i ≤ x (i + 1))
    (hM : ∀ i < n, 0 ≤ M i) (hlh : ∀ i < n, lo i ≤ hi i)
    (hb : ∀ i < n, x i < x (i + 1) → (lo i ≤ f (tv i) ∧ f (tv i) ≤ hi i) ∧
      ∀ s ∈ Set.Icc (x i) (x (i + 1)), ∀ u ∈ Set.Icc (x i) (x (i + 1)),
        |f s - f u| ≤ M i * |s - u|) :
    IntervalIntegrable f volume (x 0) (x n) ∧
      ∃ y : ℕ → ℝ, (∀ i < n, lo i ≤ y i ∧ y i ≤ hi i) ∧
        |(∫ s in x 0..x n, f s) - ∑ i ∈ Finset.range n, (x (i + 1) - x i) * y i| ≤
          ∑ i ∈ Finset.range n, M i * ((tv i - x i) ^ 2 + (x (i + 1) - tv i) ^ 2) / 2 := by
  have hcell : ∀ i < n, IntervalIntegrable f volume (x i) (x (i + 1)) := fun i hi => by
    rcases (hx i hi).eq_or_lt with he | hlt
    · rw [he]
    · exact integrable_of_lipschitz (hx i hi) (hM i hi) (hb i hi hlt).2
  have cell : ∀ i, ∃ y, i < n → (lo i ≤ y ∧ y ≤ hi i) ∧
      |(∫ s in x i..x (i + 1), f s) - (x (i + 1) - x i) * y| ≤
        M i * ((tv i - x i) ^ 2 + (x (i + 1) - tv i) ^ 2) / 2 := fun i => by
    by_cases hi : i < n
    · have hR : 0 ≤ M i * ((tv i - x i) ^ 2 + (x (i + 1) - tv i) ^ 2) / 2 :=
        div_nonneg (mul_nonneg (hM i hi) (by positivity)) (by norm_num)
      rcases (hx i hi).eq_or_lt with he | hlt
      · refine ⟨lo i, fun _ => ⟨⟨le_rfl, hlh i hi⟩, ?_⟩⟩
        rw [he, intervalIntegral.integral_same, sub_self, zero_mul, sub_zero, abs_zero]
        exact div_nonneg (mul_nonneg (hM i hi) (by positivity)) (by norm_num)
      · obtain ⟨hy, hL⟩ := hb i hi hlt
        refine ⟨f (tv i), fun _ => ⟨hy, sample_remainder (ht i hi).1 (ht i hi).2 (hcell i hi)
          fun s hs => hL s hs (tv i) ⟨(ht i hi).1, (ht i hi).2⟩⟩⟩
    · exact ⟨0, fun h => absurd h hi⟩
  choose y hy using cell
  refine ⟨IntervalIntegrable.trans_iterate hcell, y, fun i hi => (hy i hi).1, ?_⟩
  rw [← intervalIntegral.sum_integral_adjacent_intervals (a := x) (n := n) hcell,
    ← Finset.sum_sub_distrib]
  exact (Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum fun i hi => (hy i (Finset.mem_range.mp hi)).2)

/-! ### The specification -/

/-- Valid input of the midpoint integrator: valid input of `integratePanels`, and for each cell a
finite sample point `ts[i]` in the cell and a finite Lipschitz constant `lip[i]` that is not
negative. -/
def ValidMidpoint (xs ts flo fhi lip : Array Float) (a b : Float) : Prop :=
  ValidMesh xs flo fhi a b ∧ ts.size = flo.size ∧ lip.size = flo.size ∧
    ∀ i < flo.size, Finite ts[i]!.toBits ∧ node xs i ≤ value ts[i]!.toBits ∧
      value ts[i]!.toBits ≤ node xs (i + 1) ∧ Finite lip[i]!.toBits ∧ 0 ≤ value lip[i]!.toBits

/-- On each cell of positive length, `f(ts[i])` lies in `[flo[i], fhi[i]]` and `f` has the
Lipschitz constant `lip[i]` on the closed cell. -/
def SampleBounds (f : ℝ → ℝ) (xs ts flo fhi lip : Array Float) : Prop :=
  ∀ i < flo.size, node xs i < node xs (i + 1) →
    (value flo[i]!.toBits ≤ f (value ts[i]!.toBits) ∧
      f (value ts[i]!.toBits) ≤ value fhi[i]!.toBits) ∧
    ∀ s ∈ Set.Icc (node xs i) (node xs (i + 1)), ∀ u ∈ Set.Icc (node xs i) (node xs (i + 1)),
      |f s - f u| ≤ value lip[i]!.toBits * |s - u|

/-- `Σᵢ lip[i] ((tᵢ - xᵢ)² + (xᵢ₊₁ - tᵢ)²) / 2` over the first `n` cells, the remainder of the
sampled sum; at the midpoints it is `Σᵢ lip[i] hᵢ² / 4`. -/
noncomputable def sampleRemainder (xs ts lip : Array Float) (n : ℕ) : ℝ :=
  ∑ i ∈ Finset.range n, value lip[i]!.toBits *
    ((value ts[i]!.toBits - node xs i) ^ 2 + (node xs (i + 1) - value ts[i]!.toBits) ^ 2) / 2

/-! ### The program -/

theorem validMidpoint_iff {xs ts flo fhi lip : Array Float} {a b : Float} (h1 : xs.size < 2 ^ 64)
    (h2 : flo.size < 2 ^ 64) (h3 : fhi.size < 2 ^ 64) (h4 : ts.size < 2 ^ 64)
    (h5 : lip.size < 2 ^ 64) :
    validMidpoint xs ts flo fhi lip a b = true ↔ ValidMidpoint xs ts flo fhi lip a b := by
  unfold validMidpoint ValidMidpoint
  simp only
  by_cases hs : (ts.size.toUInt64 == flo.size.toUInt64 && lip.size.toUInt64 == flo.size.toUInt64) = true
  · rw [ite_eq_left hs, Bool.and_eq_true, validMesh_iff h1 h2 h3, LeanExe.Dialect.loop_and_iff,
      toNat_toUInt64 h2]
    simp only [Bool.and_eq_true] at hs
    obtain ⟨e1, e2⟩ := hs
    have hts := size_eq_of_toUInt64 h4 h2 e1
    have hlp := size_eq_of_toUInt64 h5 h2 e2
    constructor
    · rintro ⟨hM, hF⟩
      have hxs := hM.1
      refine ⟨hM, hts, hlp, fun i hi => ?_⟩
      have := hF i hi
      rw [ofNat_toNat (hi.trans h2), ofNat_succ_toNat (by omega)] at this
      simp only [Bool.and_eq_true] at this
      obtain ⟨⟨⟨⟨f1, l1⟩, l2⟩, f2⟩, l3⟩ := this
      rw [finite_iff] at f1 f2
      have fx := hM.2.2.1.2.2.2.1 i (by omega)
      have fy := hM.2.2.1.2.2.2.1 (i + 1) (by omega)
      exact ⟨f1, (float_le_of fx f1).mp l1, (float_le_of f1 fy).mp l2, f2,
        (value_nonneg_iff f2).mp (of_decide_eq_true l3)⟩
    · rintro ⟨hM, -, -, hF⟩
      have hxs := hM.1
      refine ⟨hM, fun k hk => ?_⟩
      rw [ofNat_toNat (hk.trans h2), ofNat_succ_toNat (by omega)]
      obtain ⟨f1, l1, l2, f2, l3⟩ := hF k hk
      have fx := hM.2.2.1.2.2.2.1 k (by omega)
      have fy := hM.2.2.1.2.2.2.1 (k + 1) (by omega)
      simp only [Bool.and_eq_true]
      exact ⟨⟨⟨⟨(finite_iff _).mpr f1, (float_le_of fx f1).mpr l1⟩, (float_le_of f1 fy).mpr l2⟩,
        (finite_iff _).mpr f2⟩, decide_eq_true ((value_nonneg_iff f2).mpr l3)⟩
  · rw [ite_eq_right hs]
    simp only [Bool.false_eq_true, false_iff, not_and]
    intro _ hts hlp _
    apply hs
    simp only [Bool.and_eq_true]
    exact ⟨by rw [hts]; simp, by rw [hlp]; simp⟩

/-! ### The remainder -/

theorem outSub_up {a b : Float} (h : (outSub true a b).status = 0) :
    Finite (outSub true a b).value.toBits ∧
      value a.toBits - value b.toBits ≤ value (outSub true a b).value.toBits := by
  have o := outSub_outward true a b
  obtain ⟨-, -, fn⟩ := o.1.mp h
  obtain ⟨ev, le⟩ := o.2 h
  exact ⟨by rw [ev]; exact fn, by simpa using le⟩

theorem outMul_up {a b : Float} (h : (outMul true a b).status = 0) :
    Finite (outMul true a b).value.toBits ∧
      value a.toBits * value b.toBits ≤ value (outMul true a b).value.toBits := by
  have o := outMul_outward true a b
  obtain ⟨-, -, fn⟩ := o.1.mp h
  obtain ⟨ev, le⟩ := o.2 h
  exact ⟨by rw [ev]; exact fn, by simpa using le⟩

theorem outAdd_up {a b : Float} (h : (outAdd true a b).status = 0) :
    Finite (outAdd true a b).value.toBits ∧
      value a.toBits + value b.toBits ≤ value (outAdd true a b).value.toBits := by
  have o := outAdd_outward true a b
  obtain ⟨-, -, fn⟩ := o.1.mp h
  obtain ⟨ev, le⟩ := o.2 h
  exact ⟨by rw [ev]; exact fn, by simpa using le⟩

/-- The remainder of cell `i`: `lip[i] ((tᵢ - xᵢ)² + (xᵢ₊₁ - tᵢ)²) / 2`. -/
noncomputable def cellRho (xs ts lip : Array Float) (i : ℕ) : ℝ :=
  value lip[i]!.toBits *
    ((value ts[i]!.toBits - node xs i) ^ 2 + (node xs (i + 1) - value ts[i]!.toBits) ^ 2) / 2

/-- The steps of `cellRemainder` as opaque values. -/
theorem cellRemainder_steps (x y t m : Float) :
    ∃ d1 d2 s1 s2 s p q : Checked, d1 = outSub true t x ∧ d2 = outSub true y t ∧
      s1 = outMul true d1.value d1.value ∧ s2 = outMul true d2.value d2.value ∧
      s = outAdd true s1.value s2.value ∧ p = outMul true m s.value ∧
      q = outMul true p.value 0.5 ∧
      cellRemainder x y t m = if d1.status == 0 && d2.status == 0 && s1.status == 0 &&
          s2.status == 0 && s.status == 0 && p.status == 0 && q.status == 0 then q
        else ⟨1, 0.0⟩ :=
  ⟨_, _, _, _, _, _, _, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- An accepted bound of a cell's remainder is finite and at least `m ((t - x)² + (y - t)²) / 2`
for `x ≤ t ≤ y` and `m ≥ 0`. -/
theorem cellRemainder_lower {x y t m : Float} (h : (cellRemainder x y t m).status = 0)
    (hxt : value x.toBits ≤ value t.toBits) (hty : value t.toBits ≤ value y.toBits)
    (hm : 0 ≤ value m.toBits) :
    Finite (cellRemainder x y t m).value.toBits ∧
      value m.toBits * ((value t.toBits - value x.toBits) ^ 2 +
        (value y.toBits - value t.toBits) ^ 2) / 2 ≤ value (cellRemainder x y t m).value.toBits := by
  obtain ⟨d1, d2, s1, s2, s, p, q, e1, e2, e3, e4, e5, e6, e7, ec⟩ := cellRemainder_steps x y t m
  rw [ec] at h ⊢
  split_ifs at h ⊢ with hc
  · simp only [Bool.and_eq_true, beq_iff_eq] at hc
    obtain ⟨⟨⟨⟨⟨⟨c1, c2⟩, c3⟩, c4⟩, c5⟩, c6⟩, c7⟩ := hc
    subst e1 e2 e3 e4 e5 e6 e7
    have l1 := (outSub_up c1).2
    have l2 := (outSub_up c2).2
    have l3 := (outMul_up c3).2
    have l4 := (outMul_up c4).2
    have l5 := (outAdd_up c5).2
    have l6 := (outMul_up c6).2
    obtain ⟨f7, l7⟩ := outMul_up c7
    rw [Library.Numerics.Polynomial.half_value.2] at l7
    refine ⟨f7, ?_⟩
    set v1 := value (outSub true t x).value.toBits
    set v2 := value (outSub true y t).value.toBits
    set w1 := value (outMul true (outSub true t x).value (outSub true t x).value).value.toBits
    set w2 := value (outMul true (outSub true y t).value (outSub true y t).value).value.toBits
    set z := value (outAdd true (outMul true (outSub true t x).value (outSub true t x).value).value
      (outMul true (outSub true y t).value (outSub true y t).value).value).value.toBits
    set pv := value (outMul true m (outAdd true (outMul true (outSub true t x).value
      (outSub true t x).value).value (outMul true (outSub true y t).value
      (outSub true y t).value).value).value).value.toBits
    have a1 : 0 ≤ value t.toBits - value x.toBits := by linarith
    have a2 : 0 ≤ value y.toBits - value t.toBits := by linarith
    have q1 := mul_le_mul l1 l1 a1 (a1.trans l1)
    have q2 := mul_le_mul l2 l2 a2 (a2.trans l2)
    have e8 : (value t.toBits - value x.toBits) ^ 2 + (value y.toBits - value t.toBits) ^ 2 ≤ z := by
      nlinarith
    have e9 := mul_le_mul_of_nonneg_left e8 hm
    nlinarith
  · simp at h

theorem one_add_pow_six : ((1 : ℝ) + 1 / 2 ^ 51) ^ 6 ≤ 1 + 1 / 2 ^ 48 := by norm_num

/-- The bound of one rounded square: for `0 ≤ γ ≤ 2^101` and `0 ≤ v ≤ γ (1 + 2^-51) + 2^-1074`,
`v² ≤ γ² (1 + 2^-51)² + 2^-970`. -/
theorem sq_step {γ v : ℝ} (g0 : 0 ≤ γ) (g1 : γ ≤ 2 ^ 101) (vn : 0 ≤ v)
    (hv : v ≤ γ * (1 + 1 / 2 ^ 51) + 1 / 2 ^ 1074) :
    v * v ≤ γ ^ 2 * (1 + 1 / 2 ^ 51) ^ 2 + 1 / 2 ^ 970 := by
  have := mul_le_mul hv hv vn (by positivity)
  nlinarith

/-- One rounded square: `w ≤ γ² (1 + 2^-51)³ + 2^-968`, and `v² ≤ 2^206`. -/
theorem w_step {γ v w : ℝ} (g0 : 0 ≤ γ) (g1 : γ ≤ 2 ^ 101) (vn : 0 ≤ v)
    (hv : v ≤ γ * (1 + 1 / 2 ^ 51) + 1 / 2 ^ 1074)
    (hw : w - v * v ≤ v * v / 2 ^ 51 + 1 / 2 ^ 1073) :
    w ≤ γ ^ 2 * (1 + 1 / 2 ^ 51) ^ 3 + 1 / 2 ^ 968 ∧ v * v ≤ 2 ^ 206 := by
  have s := sq_step g0 g1 vn hv
  have hg2 : γ ^ 2 ≤ 2 ^ 202 := by nlinarith
  constructor
  · linarith
  · linarith

/-- The rounded sum of the squares. -/
theorem z_step {α β w1 w2 z : ℝ} (h1 : w1 ≤ α ^ 2 * (1 + 1 / 2 ^ 51) ^ 3 + 1 / 2 ^ 968)
    (h2 : w2 ≤ β ^ 2 * (1 + 1 / 2 ^ 51) ^ 3 + 1 / 2 ^ 968)
    (hz : z - (w1 + w2) ≤ (w1 + w2) / 2 ^ 51 + 1 / 2 ^ 1074) :
    z ≤ (α ^ 2 + β ^ 2) * (1 + 1 / 2 ^ 51) ^ 4 + 1 / 2 ^ 965 := by
  linarith

/-- The rounded product with the Lipschitz constant. -/
theorem p_step {M z S p : ℝ} (hM0 : 0 ≤ M) (hM : M ≤ 2 ^ 100)
    (hz : z ≤ S * (1 + 1 / 2 ^ 51) ^ 4 + 1 / 2 ^ 965)
    (hp : p - M * z ≤ M * z / 2 ^ 51 + 1 / 2 ^ 1073) :
    p ≤ M * S * (1 + 1 / 2 ^ 51) ^ 5 + 1 / 2 ^ 863 := by
  have h1 := mul_le_mul_of_nonneg_left hz hM0
  have h2 : M * (1 / 2 ^ 965) ≤ 2 ^ 100 * (1 / 2 ^ 965) :=
    mul_le_mul_of_nonneg_right hM (by norm_num)
  nlinarith

/-- The rounded half. -/
theorem q_step {ρ p q : ℝ} (hρ : 0 ≤ ρ) (hp : p ≤ 2 * ρ * (1 + 1 / 2 ^ 51) ^ 5 + 1 / 2 ^ 863)
    (hq : q - p * (1 / 2) ≤ p * (1 / 2) / 2 ^ 51 + 1 / 2 ^ 1073) :
    q ≤ ρ * (1 + 1 / 2 ^ 48) + 1 / 2 ^ 862 := by
  have h6 := mul_le_mul_of_nonneg_left one_add_pow_six hρ
  nlinarith

/-- A cell `[x, y]` within `[-2^100, 2^100]`, a sample point `t` in it, and a Lipschitz constant
`0 ≤ m ≤ 2^100` give an accepted bound of the remainder at most
`m ((t - x)² + (y - t)²) / 2 (1 + 2^-48) + 2^-862`. -/
theorem cellRemainder_close {x y t m : Float} (fx : Finite x.toBits) (fy : Finite y.toBits)
    (ft : Finite t.toBits) (fm : Finite m.toBits) (hxt : value x.toBits ≤ value t.toBits)
    (hty : value t.toBits ≤ value y.toBits) (hm0 : 0 ≤ value m.toBits)
    (hx : |value x.toBits| ≤ 2 ^ 100) (hy : |value y.toBits| ≤ 2 ^ 100)
    (hm : value m.toBits ≤ 2 ^ 100) :
    (cellRemainder x y t m).status = 0 ∧
      value (cellRemainder x y t m).value.toBits ≤
        value m.toBits * ((value t.toBits - value x.toBits) ^ 2 +
          (value y.toBits - value t.toBits) ^ 2) / 2 * (1 + 1 / 2 ^ 48) + 1 / 2 ^ 862 := by
  obtain ⟨d1, d2, s1, s2, s, p, q, e1, e2, e3, e4, e5, e6, e7, ec⟩ := cellRemainder_steps x y t m
  have hx' := abs_le.mp hx
  have hy' := abs_le.mp hy
  set α := value t.toBits - value x.toBits with hα
  set β := value y.toBits - value t.toBits with hβ
  have a0 : 0 ≤ α := by linarith
  have b0 : 0 ≤ β := by linarith
  have a1 : α ≤ 2 ^ 101 := by linarith
  have b1 : β ≤ 2 ^ 101 := by linarith
  -- the two differences
  obtain ⟨c1, f1⟩ := outSub_close true ft fx (by rw [abs_of_nonneg a0]; linarith)
  obtain ⟨c2, f2⟩ := outSub_close true fy ft (by rw [abs_of_nonneg b0]; linarith)
  have n1 := (abs_le.mp (outSub_near c1)).2
  have n2 := (abs_le.mp (outSub_near c2)).2
  have u1 := (outSub_up c1).2
  have u2 := (outSub_up c2).2
  rw [← e1] at c1 f1 n1 u1
  rw [← e2] at c2 f2 n2 u2
  rw [← hα, abs_of_nonneg a0] at n1
  rw [← hβ, abs_of_nonneg b0] at n2
  rw [← hα] at u1
  rw [← hβ] at u2
  have v1n : 0 ≤ value d1.value.toBits := a0.trans u1
  have v2n : 0 ≤ value d2.value.toBits := b0.trans u2
  have hv1 : value d1.value.toBits ≤ α * (1 + 1 / 2 ^ 51) + 1 / 2 ^ 1074 := by linarith
  have hv2 : value d2.value.toBits ≤ β * (1 + 1 / 2 ^ 51) + 1 / 2 ^ 1074 := by linarith
  have sb1 := (sq_step a0 a1 v1n hv1).trans (by nlinarith : _ ≤ (2 : ℝ) ^ 206)
  have sb2 := (sq_step b0 b1 v2n hv2).trans (by nlinarith : _ ≤ (2 : ℝ) ^ 206)
  -- the squares
  obtain ⟨c3, f3, n3⟩ := outMul_close true f1 f1 (by
    rw [abs_of_nonneg (mul_nonneg v1n v1n)]; linarith)
  obtain ⟨c4, f4, n4⟩ := outMul_close true f2 f2 (by
    rw [abs_of_nonneg (mul_nonneg v2n v2n)]; linarith)
  have u3 := (outMul_up c3).2
  have u4 := (outMul_up c4).2
  have n3' := (abs_le.mp n3).2
  have n4' := (abs_le.mp n4).2
  rw [← e3] at c3 f3 n3' u3
  rw [← e4] at c4 f4 n4' u4
  rw [abs_of_nonneg (mul_nonneg v1n v1n)] at n3'
  rw [abs_of_nonneg (mul_nonneg v2n v2n)] at n4'
  have hw1 := (w_step a0 a1 v1n hv1 n3').1
  have hw2 := (w_step b0 b1 v2n hv2 n4').1
  have w1n : 0 ≤ value s1.value.toBits := (mul_nonneg v1n v1n).trans u3
  have w2n : 0 ≤ value s2.value.toBits := (mul_nonneg v2n v2n).trans u4
  have ha2 : α ^ 2 ≤ 2 ^ 202 := by nlinarith
  have hb2 : β ^ 2 ≤ 2 ^ 202 := by nlinarith
  -- the sum
  obtain ⟨c5, f5, n5⟩ := outAdd_close true f3 f4 (by
    rw [abs_of_nonneg (add_nonneg w1n w2n)]; linarith)
  have u5 := (outAdd_up c5).2
  have n5' := (abs_le.mp n5).2
  rw [← e5] at c5 f5 n5' u5
  rw [abs_of_nonneg (add_nonneg w1n w2n)] at n5'
  have hz := z_step hw1 hw2 n5'
  have zn : 0 ≤ value s.value.toBits := (add_nonneg w1n w2n).trans u5
  have hz2 : value s.value.toBits ≤ 2 ^ 210 := by linarith
  -- the product with m
  have hmz : value m.toBits * value s.value.toBits ≤ 2 ^ 100 * 2 ^ 210 :=
    mul_le_mul hm hz2 zn (by norm_num)
  obtain ⟨c6, f6, n6⟩ := outMul_close true fm f5 (by
    rw [abs_of_nonneg (mul_nonneg hm0 zn)]; linarith)
  have u6 := (outMul_up c6).2
  have n6' := (abs_le.mp n6).2
  rw [← e6] at c6 f6 n6' u6
  rw [abs_of_nonneg (mul_nonneg hm0 zn)] at n6'
  have hp := p_step hm0 hm hz n6'
  have pn : 0 ≤ value p.value.toBits := (mul_nonneg hm0 zn).trans u6
  -- the half
  have hh := Library.Numerics.Polynomial.half_value
  have hmab : value m.toBits * (α ^ 2 + β ^ 2) ≤ 2 ^ 100 * (2 ^ 202 + 2 ^ 202) :=
    mul_le_mul hm (by linarith) (by positivity) (by norm_num)
  have hp2 : value p.value.toBits ≤ 2 ^ 400 := by linarith
  have ph : 0 ≤ value p.value.toBits * (1 / 2) := mul_nonneg pn (by norm_num)
  obtain ⟨c7, -, n7⟩ := outMul_close true f6 hh.1 (by
    rw [hh.2, abs_of_nonneg ph]; linarith)
  have n7' := (abs_le.mp n7).2
  rw [← e7] at c7 n7'
  rw [hh.2, abs_of_nonneg ph] at n7'
  have hst : cellRemainder x y t m = q := by
    rw [ec, if_pos (by simp [c1, c2, c3, c4, c5, c6, c7])]
  rw [hst]
  refine ⟨c7, ?_⟩
  have hρ : 0 ≤ value m.toBits * (α ^ 2 + β ^ 2) / 2 := by positivity
  have hp' : value p.value.toBits ≤
      2 * (value m.toBits * (α ^ 2 + β ^ 2) / 2) * (1 + 1 / 2 ^ 51) ^ 5 + 1 / 2 ^ 863 := by
    have : 2 * (value m.toBits * (α ^ 2 + β ^ 2) / 2) = value m.toBits * (α ^ 2 + β ^ 2) := by ring
    rw [this]; exact hp
  exact q_step hρ hp' n7'

/-- The finiteness, the order, and the bounds of the cells that valid input gives. -/
def CellFacts (xs ts lip : Array Float) (n : ℕ) : Prop :=
  ∀ i < n, Finite xs[i]!.toBits ∧ Finite xs[i + 1]!.toBits ∧ Finite ts[i]!.toBits ∧
    Finite lip[i]!.toBits ∧ node xs i ≤ value ts[i]!.toBits ∧
    value ts[i]!.toBits ≤ node xs (i + 1) ∧ 0 ≤ value lip[i]!.toBits

theorem remainderSum_eq (xs ts lip : Array Float) (n : UInt64) :
    remainderSum xs ts lip n = LeanExe.loop n (⟨0, 0.0⟩ : Checked) fun i s =>
      if s.status == 0 &&
          (cellRemainder xs[i.toNat]! xs[(i + 1).toNat]! ts[i.toNat]! lip[i.toNat]!).status == 0
      then outAdd true s.value
        (cellRemainder xs[i.toNat]! xs[(i + 1).toNat]! ts[i.toNat]! lip[i.toNat]!).value
      else ⟨1, 0.0⟩ := rfl

/-- An accepted bound of the remainders is finite and at least `sampleRemainder`. -/
theorem remainderSum_lower {xs ts lip : Array Float} {n : UInt64}
    (hc : CellFacts xs ts lip n.toNat) (h : (remainderSum xs ts lip n).status = 0) :
    Finite (remainderSum xs ts lip n).value.toBits ∧
      sampleRemainder xs ts lip n.toNat ≤ value (remainderSum xs ts lip n).value.toBits := by
  have hn : n.toNat < 2 ^ 64 := n.toNat_lt
  rw [remainderSum_eq] at h ⊢
  have key := LeanExe.Dialect.loop_induction (n := n) (init := (⟨0, 0.0⟩ : Checked))
    (f := fun i s =>
      if s.status == 0 &&
          (cellRemainder xs[i.toNat]! xs[(i + 1).toNat]! ts[i.toNat]! lip[i.toNat]!).status == 0
      then outAdd true s.value
        (cellRemainder xs[i.toNat]! xs[(i + 1).toNat]! ts[i.toNat]! lip[i.toNat]!).value
      else ⟨1, 0.0⟩)
    (fun k s => s.status = 0 → Finite s.value.toBits ∧
      sampleRemainder xs ts lip k ≤ value s.value.toBits)
    (fun _ => ⟨zero_lit_value.1, by simp [sampleRemainder, zero_lit_value.2]⟩)
    (fun k s hk ih hs => by
      rw [ofNat_toNat (by omega), ofNat_succ_toNat (by omega)] at hs ⊢
      split_ifs at hs ⊢ with hcd
      · simp only [Bool.and_eq_true, beq_iff_eq] at hcd
        obtain ⟨f0, l0⟩ := ih hcd.1
        obtain ⟨fx, fy, ft, fl, l1, l2, l3⟩ := hc k hk
        obtain ⟨-, lq⟩ := cellRemainder_lower hcd.2 l1 l2 l3
        obtain ⟨fn, ln⟩ := outAdd_up hs
        refine ⟨fn, ?_⟩
        rw [sampleRemainder, Finset.sum_range_succ]
        exact le_trans (add_le_add l0 lq) ln
      · simp at hs)
  exact key h

theorem cellRho_le {xs ts lip : Array Float} {i : ℕ} (hx : |node xs i| ≤ 2 ^ 100)
    (hy : |node xs (i + 1)| ≤ 2 ^ 100) (h1 : node xs i ≤ value ts[i]!.toBits)
    (h2 : value ts[i]!.toBits ≤ node xs (i + 1)) (hm0 : 0 ≤ value lip[i]!.toBits)
    (hm : value lip[i]!.toBits ≤ 2 ^ 100) : 0 ≤ cellRho xs ts lip i ∧ cellRho xs ts lip i ≤ 2 ^ 302 := by
  unfold cellRho
  have hx' := abs_le.mp hx
  have hy' := abs_le.mp hy
  have e : (value ts[i]!.toBits - node xs i) ^ 2 + (node xs (i + 1) - value ts[i]!.toBits) ^ 2 ≤
      2 ^ 202 + 2 ^ 202 := by nlinarith
  constructor
  · positivity
  · have := mul_le_mul hm e (by positivity) (by norm_num)
    linarith

/-- For cells within `[-2^100, 2^100]` and Lipschitz constants at most `2^100`, fewer than `2^29`
cells give an accepted bound of the remainders at most `(1 + 2^-20) Rm + n 2^-860`. -/
theorem remainderSum_close {xs ts lip : Array Float} {n : UInt64} (hn : n.toNat ≤ 2 ^ 29)
    (hc : CellFacts xs ts lip n.toNat)
    (hb : ∀ i ≤ n.toNat, |node xs i| ≤ 2 ^ 100)
    (hl : ∀ i < n.toNat, value lip[i]!.toBits ≤ 2 ^ 100) :
    (remainderSum xs ts lip n).status = 0 ∧
      value (remainderSum xs ts lip n).value.toBits ≤
        sampleRemainder xs ts lip n.toNat * (1 + 1 / 2 ^ 20) + n.toNat / 2 ^ 860 := by
  have hn64 : n.toNat < 2 ^ 64 := n.toNat_lt
  set Q : ℕ → ℝ := fun k =>
    ∑ i ∈ Finset.range k, (cellRho xs ts lip i * (1 + 1 / 2 ^ 48) + 1 / 2 ^ 862) with hQ
  have hrho : ∀ i < n.toNat, 0 ≤ cellRho xs ts lip i ∧ cellRho xs ts lip i ≤ 2 ^ 302 :=
    fun i hi => by
      obtain ⟨-, -, -, -, l1, l2, l3⟩ := hc i hi
      exact cellRho_le (hb i hi.le) (hb (i + 1) hi) l1 l2 l3 (hl i hi)
  have hQ0 : ∀ k ≤ n.toNat, 0 ≤ Q k ∧ Q k ≤ k * 2 ^ 304 := fun k hk => by
    refine ⟨Finset.sum_nonneg fun i hi => by
      have := (hrho i (by have := Finset.mem_range.mp hi; omega)).1; positivity, ?_⟩
    calc Q k ≤ ∑ i ∈ Finset.range k, (2 : ℝ) ^ 304 := Finset.sum_le_sum fun i hi => by
          have := (hrho i (by have := Finset.mem_range.mp hi; omega)).2
          nlinarith
      _ = k * 2 ^ 304 := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  rw [remainderSum_eq]
  have key := LeanExe.Dialect.loop_induction (n := n) (init := (⟨0, 0.0⟩ : Checked))
    (f := fun i s =>
      if s.status == 0 &&
          (cellRemainder xs[i.toNat]! xs[(i + 1).toNat]! ts[i.toNat]! lip[i.toNat]!).status == 0
      then outAdd true s.value
        (cellRemainder xs[i.toNat]! xs[(i + 1).toNat]! ts[i.toNat]! lip[i.toNat]!).value
      else ⟨1, 0.0⟩)
    (fun k s => k ≤ n.toNat → s.status = 0 ∧ Finite s.value.toBits ∧ 0 ≤ value s.value.toBits ∧
      value s.value.toBits ≤ (1 + 2 * k / 2 ^ 51) * Q k + 2 * k / 2 ^ 1074)
    (fun _ => ⟨rfl, zero_lit_value.1, by rw [zero_lit_value.2], by
      simp [hQ, zero_lit_value.2]⟩)
    (fun k s hk ih hkn => by
      obtain ⟨s0, fs, sn, su⟩ := ih (by omega)
      obtain ⟨fx, fy, ft, fl, l1, l2, l3⟩ := hc k hk
      obtain ⟨cq, uq⟩ := cellRemainder_close fx fy ft fl l1 l2 l3 (hb k hk.le) (hb (k + 1) hk)
        (hl k hk)
      obtain ⟨fq, lq⟩ := cellRemainder_lower cq l1 l2 l3
      obtain ⟨r0, r1⟩ := hrho k hk
      obtain ⟨q0, q1⟩ := hQ0 k hk.le
      rw [ofNat_toNat (by omega), ofNat_succ_toNat (by omega)]
      have hcd : (s.status == 0 && (cellRemainder xs[k]! xs[k + 1]! ts[k]! lip[k]!).status == 0) =
          true := by simp [s0, cq]
      rw [ite_eq_left hcd]
      set q := value (cellRemainder xs[k]! xs[k + 1]! ts[k]! lip[k]!).value.toBits
      change cellRho xs ts lip k ≤ q at lq
      change q ≤ cellRho xs ts lip k * (1 + 1 / 2 ^ 48) + 1 / 2 ^ 862 at uq
      have hkr : (k : ℝ) < 2 ^ 29 := by exact_mod_cast (lt_of_lt_of_le hk hn)
      have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      have hsum : value s.value.toBits + q ≤ 2 ^ 899 := by
        have hQk : Q k ≤ 2 ^ 29 * 2 ^ 304 := q1.trans (by nlinarith)
        have h2k : 2 * (k : ℝ) / 2 ^ 51 ≤ 1 := by
          rw [div_le_one (by norm_num)]; nlinarith
        have : (1 + 2 * (k : ℝ) / 2 ^ 51) * Q k ≤ 2 * (2 ^ 29 * 2 ^ 304) := by nlinarith
        nlinarith
      have hsq0 : 0 ≤ value s.value.toBits + q := by linarith
      obtain ⟨cn, fn, nn⟩ := outAdd_close true fs fq (by rw [abs_of_nonneg hsq0]; exact hsum)
      have un := (outAdd_up cn).2
      have hnn := (abs_le.mp nn).2
      rw [abs_of_nonneg hsq0] at hnn
      have eQ : Q (k + 1) = Q k + (cellRho xs ts lip k * (1 + 1 / 2 ^ 48) + 1 / 2 ^ 862) := by
        simp only [hQ]
        rw [Finset.sum_range_succ]
      refine ⟨cn, fn, by linarith, ?_⟩
      rw [eQ]
      push_cast
      nlinarith)
  obtain ⟨s0, -, -, su⟩ := key le_rfl
  refine ⟨s0, su.trans ?_⟩
  have hR : Q n.toNat = sampleRemainder xs ts lip n.toNat * (1 + 1 / 2 ^ 48) +
      n.toNat / 2 ^ 862 := by
    simp only [hQ, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    rw [sampleRemainder, Finset.sum_mul]
    unfold cellRho
    ring
  rw [hR]
  have hNr : (n.toNat : ℝ) ≤ 2 ^ 29 := by exact_mod_cast hn
  have hRm0 : 0 ≤ sampleRemainder xs ts lip n.toNat :=
    Finset.sum_nonneg fun i hi => (hrho i (Finset.mem_range.mp hi)).1
  have hN0 : (0 : ℝ) ≤ n.toNat := Nat.cast_nonneg _
  nlinarith

theorem cellFacts_of_valid {xs ts flo fhi lip : Array Float} {a b : Float}
    (h2 : flo.size < 2 ^ 64) (hV : ValidMidpoint xs ts flo fhi lip a b) :
    CellFacts xs ts lip flo.size.toUInt64.toNat := by
  obtain ⟨⟨hxs, -, hN, -⟩, -, -, hF⟩ := hV
  rw [toNat_toUInt64 h2]
  intro i hi
  obtain ⟨ft, l1, l2, fl, l3⟩ := hF i hi
  exact ⟨hN.2.2.2.1 i (by omega), hN.2.2.2.1 (i + 1) (by omega), ft, fl, l1, l2, l3⟩

theorem sampleRemainder_nonneg {xs ts flo fhi lip : Array Float} {a b : Float}
    (hV : ValidMidpoint xs ts flo fhi lip a b) : 0 ≤ sampleRemainder xs ts lip flo.size :=
  Finset.sum_nonneg fun i hi => div_nonneg
    (mul_nonneg (hV.2.2.2 i (Finset.mem_range.mp hi)).2.2.2.2 (by positivity)) (by norm_num)

theorem integrateMidpoint_eq (xs ts flo fhi lip : Array Float) (a b : Float) :
    integrateMidpoint xs ts flo fhi lip a b =
      if validMidpoint xs ts flo fhi lip a b then
        if (widthsOk xs flo.size.toUInt64 &&
            (remainderSum xs ts lip flo.size.toUInt64).status == 0) then
          weightedSum (widthLo xs flo.size.toUInt64) (widthHi xs flo.size.toUInt64) flo fhi
            (remainderSum xs ts lip flo.size.toUInt64).value
        else ⟨1, 0.0, 0.0⟩
      else ⟨3, 0.0, 0.0⟩ := rfl

/-- On valid input with accepted widths and remainder, `integrateMidpoint` is the weighted sum of
the widths and the cells' intervals with the remainder's upper end, that weighted sum's input is
valid, and the remainder's upper end is at least `sampleRemainder`. -/
theorem integrateMidpoint_of_valid {xs ts flo fhi lip : Array Float} {a b : Float}
    (h1 : xs.size < 2 ^ 64) (h2 : flo.size < 2 ^ 64) (h3 : fhi.size < 2 ^ 64)
    (h4 : ts.size < 2 ^ 64) (h5 : lip.size < 2 ^ 64)
    (hv : validMidpoint xs ts flo fhi lip a b = true) (hw : widthsOk xs flo.size.toUInt64 = true)
    (hr : (remainderSum xs ts lip flo.size.toUInt64).status = 0) :
    let R := remainderSum xs ts lip flo.size.toUInt64
    integrateMidpoint xs ts flo fhi lip a b =
        weightedSum (widthLo xs flo.size.toUInt64) (widthHi xs flo.size.toUInt64) flo fhi R.value ∧
      ValidSum (widthLo xs flo.size.toUInt64) (widthHi xs flo.size.toUInt64) flo fhi R.value ∧
      sampleRemainder xs ts lip flo.size ≤ value R.value.toBits := by
  intro R
  have hV := (validMidpoint_iff h1 h2 h3 h4 h5).mp hv
  have hw' := widthsOk_iff.mp hw
  rw [toNat_toUInt64 h2] at hw'
  obtain ⟨⟨e1, e2, e3, -, -, hall⟩, -⟩ := widths_valid h2 hV.1 hw'
  have hc := remainderSum_lower (cellFacts_of_valid h2 hV) hr
  rw [toNat_toUInt64 h2] at hc
  have hR := sampleRemainder_nonneg hV
  refine ⟨?_, ⟨e1, e2, e3, hc.1, hR.trans hc.2, hall⟩, hc.2⟩
  rw [integrateMidpoint_eq, ite_eq_left hv, ite_eq_left (by rw [hw, hr]; rfl)]

/-- The status of `integrateMidpoint` is 0, 1, or 3, and it is 3 exactly for input that is not
`ValidMidpoint`, for arrays of fewer than `2^64` elements. -/
theorem integrateMidpoint_status {xs ts flo fhi lip : Array Float} {a b : Float}
    (h1 : xs.size < 2 ^ 64) (h2 : flo.size < 2 ^ 64) (h3 : fhi.size < 2 ^ 64)
    (h4 : ts.size < 2 ^ 64) (h5 : lip.size < 2 ^ 64) :
    let res := integrateMidpoint xs ts flo fhi lip a b
    (res.status = 0 ∨ res.status = 1 ∨ res.status = 3) ∧
      (res.status = 3 ↔ ¬ValidMidpoint xs ts flo fhi lip a b) := by
  dsimp only
  rw [← validMidpoint_iff h1 h2 h3 h4 h5]
  cases hv : validMidpoint xs ts flo fhi lip a b
  · rw [integrateMidpoint_eq, hv]; simp
  · by_cases hc : (widthsOk xs flo.size.toUInt64 &&
        (remainderSum xs ts lip flo.size.toUInt64).status == 0) = true
    · simp only [Bool.and_eq_true, beq_iff_eq] at hc
      obtain ⟨e, hVS, -⟩ := integrateMidpoint_of_valid h1 h2 h3 h4 h5 hv hc.1 hc.2
      rw [e]
      have hs1 : (widthLo xs flo.size.toUInt64).size < 2 ^ 64 := by
        rw [widthLo, LeanExe.Dialect.build_size, toNat_toUInt64 h2]; exact h2
      have hs2 : (widthHi xs flo.size.toUInt64).size < 2 ^ 64 := by
        rw [widthHi, LeanExe.Dialect.build_size, toNat_toUInt64 h2]; exact h2
      obtain ⟨hs, h3s⟩ := weightedSum_status (widthLo xs flo.size.toUInt64)
        (widthHi xs flo.size.toUInt64) flo fhi (remainderSum xs ts lip flo.size.toUInt64).value
      have hvs := (validSum_iff hs1 hs2 h2 h3).mpr hVS
      simp only [not_true_eq_false, iff_false]
      rcases hs with h | h | h
      · exact ⟨.inl h, by rw [h]; decide⟩
      · exact ⟨.inr (.inl h), by rw [h]; decide⟩
      · exact absurd (h3s.mp h) (by rw [hvs]; decide)
    · rw [integrateMidpoint_eq, hv, ite_eq_right hc]; simp

/-- An accepted result comes from valid input with accepted widths and remainder. -/
theorem integrateMidpoint_accepted {xs ts flo fhi lip : Array Float} {a b : Float}
    (h : (integrateMidpoint xs ts flo fhi lip a b).status = 0) :
    validMidpoint xs ts flo fhi lip a b = true ∧ widthsOk xs flo.size.toUInt64 = true ∧
      (remainderSum xs ts lip flo.size.toUInt64).status = 0 := by
  cases hv : validMidpoint xs ts flo fhi lip a b
  · rw [integrateMidpoint_eq, hv] at h; simp at h
  · by_cases hc : (widthsOk xs flo.size.toUInt64 &&
        (remainderSum xs ts lip flo.size.toUInt64).status == 0) = true
    · simp only [Bool.and_eq_true, beq_iff_eq] at hc
      exact ⟨rfl, hc.1, hc.2⟩
    · rw [integrateMidpoint_eq, hv, ite_eq_right hc] at h; simp at h

/-- The widths' arrays of accepted input and their facts. -/
theorem midpoint_widths {xs ts flo fhi lip : Array Float} {a b : Float}
    (h1 : xs.size < 2 ^ 64) (h2 : flo.size < 2 ^ 64) (h3 : fhi.size < 2 ^ 64)
    (h4 : ts.size < 2 ^ 64) (h5 : lip.size < 2 ^ 64)
    (h : (integrateMidpoint xs ts flo fhi lip a b).status = 0) :
    let R := remainderSum xs ts lip flo.size.toUInt64
    ValidMidpoint xs ts flo fhi lip a b ∧
      integrateMidpoint xs ts flo fhi lip a b =
        weightedSum (widthLo xs flo.size.toUInt64) (widthHi xs flo.size.toUInt64) flo fhi R.value ∧
      sampleRemainder xs ts lip flo.size ≤ value R.value.toBits ∧
      (∀ j < flo.size, value (widthLo xs flo.size.toUInt64)[j]!.toBits ≤ width xs j ∧
        width xs j ≤ value (widthHi xs flo.size.toUInt64)[j]!.toBits) := by
  intro R
  obtain ⟨hv, hw, hr⟩ := integrateMidpoint_accepted h
  have hV := (validMidpoint_iff h1 h2 h3 h4 h5).mp hv
  obtain ⟨e, -, hRm⟩ := integrateMidpoint_of_valid h1 h2 h3 h4 h5 hv hw hr
  have hw' := widthsOk_iff.mp hw
  rw [toNat_toUInt64 h2] at hw'
  exact ⟨hV, e, hRm, (widths_valid h2 hV.1 hw').2⟩

/-- **Soundness of the midpoint rule.**  An accepted result comes from valid input and contains
the integral over `[a, b]` of every `f` that, on each cell of positive length, has `f(ts[i])` in
`[flo[i], fhi[i]]` and the Lipschitz constant `lip[i]`. -/
theorem integrateMidpoint_sound {xs ts flo fhi lip : Array Float} {a b : Float}
    (h1 : xs.size < 2 ^ 64) (h2 : flo.size < 2 ^ 64) (h3 : fhi.size < 2 ^ 64)
    (h4 : ts.size < 2 ^ 64) (h5 : lip.size < 2 ^ 64)
    (h : (integrateMidpoint xs ts flo fhi lip a b).status = 0) :
    ValidMidpoint xs ts flo fhi lip a b ∧
      ∀ f : ℝ → ℝ, SampleBounds f xs ts flo fhi lip →
        Contains (integrateMidpoint xs ts flo fhi lip a b)
          (∫ t in (value a.toBits)..(value b.toBits), f t) := by
  obtain ⟨hV, e, hRm, hwb⟩ := midpoint_widths h1 h2 h3 h4 h5 h
  refine ⟨hV, fun f hb => ?_⟩
  have hs : (widthLo xs flo.size.toUInt64).size = flo.size := by
    rw [widthLo, LeanExe.Dialect.build_size, toNat_toUInt64 h2]
  have hs' : (widthHi xs flo.size.toUInt64).size < 2 ^ 64 := by
    rw [widthHi, LeanExe.Dialect.build_size, toNat_toUInt64 h2]; exact h2
  rw [e] at h ⊢
  obtain ⟨-, hc⟩ := weightedSum_sound (by rw [hs]; exact h2) hs' h2 h3 h
  obtain ⟨⟨hxs, -, hN, hFl⟩, -, -, hF⟩ := hV
  have hmono : ∀ i < flo.size, node xs i ≤ node xs (i + 1) := fun i hi =>
    hN.2.2.2.2.2.2 i (by omega)
  have h0 : node xs 0 = value a.toBits := hN.2.2.2.2.1
  have hNb : node xs flo.size = value b.toBits := by
    rw [← hN.2.2.2.2.2.1, hxs]; rfl
  obtain ⟨-, y, hy, hI⟩ := sample_mesh (f := f) (x := node xs) (n := flo.size)
    (lo := fun i => value flo[i]!.toBits) (hi := fun i => value fhi[i]!.toBits)
    (M := fun i => value lip[i]!.toBits) (tv := fun i => value ts[i]!.toBits) hmono
    (fun i hi => ⟨(hF i hi).2.1, (hF i hi).2.2.1⟩) (fun i hi => (hF i hi).2.2.2.2)
    (fun i hi => (hFl i hi).2.2) hb
  rw [h0, hNb] at hI
  have hj : ∀ j : Fin (widthLo xs flo.size.toUInt64).size, j.val < flo.size := fun j =>
    lt_of_lt_of_eq j.isLt hs
  refine hc (fun j => width xs j.val) ⟨fun j => (hwb j.val (hj j)).1,
    fun j => (hwb j.val (hj j)).2⟩ (fun j => y j.val)
    ⟨fun j => (hy j.val (hj j)).1, fun j => (hy j.val (hj j)).2⟩ _ ?_
  have hdot : (fun j : Fin (widthLo xs flo.size.toUInt64).size => width xs j.val) ⬝ᵥ
      (fun j => y j.val) = ∑ i ∈ Finset.range flo.size, width xs i * y i := by
    simp only [dotProduct]
    rw [Fin.sum_univ_eq_sum_range (fun i => width xs i * y i), hs]
  rw [hdot]
  exact hI.trans hRm

/-- **The bracket of the midpoint rule.**  The ends of an accepted result are finite and ordered
and lie at or beyond `panelLow - sampleRemainder` and `panelHigh + sampleRemainder`. -/
theorem integrateMidpoint_ends {xs ts flo fhi lip : Array Float} {a b : Float}
    (h1 : xs.size < 2 ^ 64) (h2 : flo.size < 2 ^ 64) (h3 : fhi.size < 2 ^ 64)
    (h4 : ts.size < 2 ^ 64) (h5 : lip.size < 2 ^ 64)
    (h : (integrateMidpoint xs ts flo fhi lip a b).status = 0) :
    let res := integrateMidpoint xs ts flo fhi lip a b
    let Rm := sampleRemainder xs ts lip flo.size
    Finite res.lo.toBits ∧ Finite res.hi.toBits ∧ value res.lo.toBits ≤ value res.hi.toBits ∧
      value res.lo.toBits ≤ panelLow xs flo - Rm ∧
      panelHigh xs flo fhi + Rm ≤ value res.hi.toBits := by
  dsimp only
  obtain ⟨hV, e, hRm, hwb⟩ := midpoint_widths h1 h2 h3 h4 h5 h
  have hs : (widthLo xs flo.size.toUInt64).size = flo.size := by
    rw [widthLo, LeanExe.Dialect.build_size, toNat_toUInt64 h2]
  have hs' : (widthHi xs flo.size.toUInt64).size < 2 ^ 64 := by
    rw [widthHi, LeanExe.Dialect.build_size, toNat_toUInt64 h2]; exact h2
  have hFl := hV.1.2.2.2
  rw [e] at h ⊢
  obtain ⟨f1, f2, o, l, u⟩ := weightedSum_ends (by rw [hs]; exact h2) hs' h2 h3 h
  set W1 := widthLo xs flo.size.toUInt64
  set W2 := widthHi xs flo.size.toUInt64
  set R := remainderSum xs ts lip flo.size.toUInt64
  have eL : sumLow (vec W1.size W1) (vec W1.size W2) (vec W1.size flo) (vec W1.size fhi) =
      ∑ i ∈ Finset.range flo.size, prodLow (value W1[i]!.toBits) (value W2[i]!.toBits)
        (value flo[i]!.toBits) (value fhi[i]!.toBits) := by
    rw [← hs]
    exact Fin.sum_univ_eq_sum_range (fun i => prodLow (value W1[i]!.toBits) (value W2[i]!.toBits)
        (value flo[i]!.toBits) (value fhi[i]!.toBits)) _
  have eU : sumHigh (vec W1.size W1) (vec W1.size W2) (vec W1.size flo) (vec W1.size fhi) =
      ∑ i ∈ Finset.range flo.size, prodHigh (value W1[i]!.toBits) (value W2[i]!.toBits)
        (value flo[i]!.toBits) (value fhi[i]!.toBits) := by
    rw [← hs]
    exact Fin.sum_univ_eq_sum_range (fun i => prodHigh (value W1[i]!.toBits) (value W2[i]!.toBits)
        (value flo[i]!.toBits) (value fhi[i]!.toBits)) _
  rw [eL] at l
  rw [eU] at u
  have sL : ∑ i ∈ Finset.range flo.size, prodLow (value W1[i]!.toBits) (value W2[i]!.toBits)
      (value flo[i]!.toBits) (value fhi[i]!.toBits) ≤ panelLow xs flo :=
    Finset.sum_le_sum fun j hj => prodLow_le (hwb j (Finset.mem_range.mp hj)).1
      (hwb j (Finset.mem_range.mp hj)).2 le_rfl (hFl j (Finset.mem_range.mp hj)).2.2
  have sU : panelHigh xs flo fhi ≤ ∑ i ∈ Finset.range flo.size, prodHigh (value W1[i]!.toBits)
      (value W2[i]!.toBits) (value flo[i]!.toBits) (value fhi[i]!.toBits) :=
    Finset.sum_le_sum fun j hj => le_prodHigh (hwb j (Finset.mem_range.mp hj)).1
      (hwb j (Finset.mem_range.mp hj)).2 (hFl j (Finset.mem_range.mp hj)).2.2 le_rfl
  exact ⟨f1, f2, o, by linarith, by linarith⟩

/-! ### Acceptance and distance -/

/-- On valid input with `|a|` and `|b|` at most `2^100`, every point of the mesh is at most `2^100`
in magnitude. -/
theorem nodes_bounded {xs flo fhi : Array Float} {a b : Float} (hM : ValidMesh xs flo fhi a b)
    (ha : |value a.toBits| ≤ 2 ^ 100) (hb : |value b.toBits| ≤ 2 ^ 100) :
    ∀ i ≤ flo.size, |node xs i| ≤ 2 ^ 100 := by
  obtain ⟨hxs, -, hN, -⟩ := hM
  have hmono : ∀ i < flo.size, node xs i ≤ node xs (i + 1) := fun i hi =>
    hN.2.2.2.2.2.2 i (by omega)
  have h0 : node xs 0 = value a.toBits := hN.2.2.2.2.1
  have hNb : node xs flo.size = value b.toBits := by
    rw [← hN.2.2.2.2.2.1, hxs]; rfl
  intro i hi
  have l1 := seq_mono hmono (Nat.zero_le i) hi
  have l2 := seq_mono hmono hi le_rfl
  rw [h0] at l1
  rw [hNb] at l2
  have := abs_le.mp ha
  have := abs_le.mp hb
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- On valid input with `|a|`, `|b|`, and every Lipschitz constant at most `2^100` and fewer than
`2^29` cells, the bound of the remainders is accepted and lies in
`[Rm, (1 + 2^-20) Rm + N 2^-860]`. -/
theorem remainder_close {xs ts flo fhi lip : Array Float} {a b : Float} (hn : flo.size < 2 ^ 29)
    (hV : ValidMidpoint xs ts flo fhi lip a b) (ha : |value a.toBits| ≤ 2 ^ 100)
    (hb : |value b.toBits| ≤ 2 ^ 100) (hlip : ∀ i < flo.size, value lip[i]!.toBits ≤ 2 ^ 100) :
    let R := remainderSum xs ts lip flo.size.toUInt64
    let Rm := sampleRemainder xs ts lip flo.size
    R.status = 0 ∧ Finite R.value.toBits ∧ Rm ≤ value R.value.toBits ∧
      value R.value.toBits ≤ Rm * (1 + 1 / 2 ^ 20) + flo.size / 2 ^ 860 := by
  have h2 : flo.size < 2 ^ 64 := hn.trans (by norm_num)
  have hc := cellFacts_of_valid h2 hV
  have hbd := nodes_bounded hV.1 ha hb
  obtain ⟨s0, su⟩ := remainderSum_close (xs := xs) (ts := ts) (lip := lip)
    (n := flo.size.toUInt64) (by rw [toNat_toUInt64 h2]; omega) hc
    (by rw [toNat_toUInt64 h2]; exact hbd) (by rw [toNat_toUInt64 h2]; exact hlip)
  obtain ⟨f0, l0⟩ := remainderSum_lower hc s0
  rw [toNat_toUInt64 h2] at su l0
  exact ⟨s0, f0, l0, su⟩

/-- **Acceptance of the midpoint rule.**  Valid input of fewer than `2^29` cells with `a`, `b`,
and every Lipschitz constant at most `2^100` in magnitude and `S + Z 2^-1073 ≤ 2^896`, for
`S = panelMag` and `Z = valueMag`, is accepted. -/
theorem integrateMidpoint_accepts {xs ts flo fhi lip : Array Float} {a b : Float}
    (h1 : xs.size < 2 ^ 64) (hn : flo.size < 2 ^ 29) (h3 : fhi.size < 2 ^ 64)
    (h4 : ts.size < 2 ^ 64) (h5 : lip.size < 2 ^ 64) (hV : ValidMidpoint xs ts flo fhi lip a b)
    (ha : |value a.toBits| ≤ 2 ^ 100) (hb : |value b.toBits| ≤ 2 ^ 100)
    (hlip : ∀ i < flo.size, value lip[i]!.toBits ≤ 2 ^ 100)
    (hm : panelMag xs flo fhi + valueMag flo fhi / 2 ^ 1073 ≤ 2 ^ 896) :
    (integrateMidpoint xs ts flo fhi lip a b).status = 0 := by
  have h2 : flo.size < 2 ^ 64 := hn.trans (by norm_num)
  have hv := (validMidpoint_iff h1 h2 h3 h4 h5).mpr hV
  obtain ⟨r0, -, -, ru⟩ := remainder_close hn hV ha hb hlip
  have hab := abs_le.mp ha
  have hbb := abs_le.mp hb
  have hw' := widths_accept hV.1 (by linarith)
  have hw : widthsOk xs flo.size.toUInt64 = true :=
    widthsOk_iff.mpr (by rw [toNat_toUInt64 h2]; exact hw')
  obtain ⟨e, hVS, -⟩ := integrateMidpoint_of_valid h1 h2 h3 h4 h5 hv hw r0
  have hs : (widthLo xs flo.size.toUInt64).size = flo.size := by
    rw [widthLo, LeanExe.Dialect.build_size, toNat_toUInt64 h2]
  rw [e]
  refine weightedSum_accepts (by rw [hs]; exact hn) hVS ?_
  have hMag := widths_mag_le h2 hV.1 hw'
  have hS := panelMag_nonneg hV.1
  have hZ := valueMag_nonneg flo fhi
  -- the remainder is small: each cell's is at most 2^302
  have hRm : sampleRemainder xs ts lip flo.size ≤ flo.size * 2 ^ 302 := by
    have hbd := nodes_bounded hV.1 ha hb
    calc sampleRemainder xs ts lip flo.size ≤ ∑ i ∈ Finset.range flo.size, (2 : ℝ) ^ 302 :=
          Finset.sum_le_sum fun i hi => by
            have hi' := Finset.mem_range.mp hi
            obtain ⟨-, l1, l2, -, l3⟩ := hV.2.2.2 i hi'
            exact (cellRho_le (hbd i hi'.le) (hbd (i + 1) hi') l1 l2 l3 (hlip i hi')).2
      _ = flo.size * 2 ^ 302 := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hNr : (flo.size : ℝ) < 2 ^ 29 := by exact_mod_cast hn
  have hR : value (remainderSum xs ts lip flo.size.toUInt64).value.toBits ≤ 2 ^ 340 := by
    nlinarith
  have : panelMag xs flo fhi / 2 ^ 51 ≤ 2 ^ 896 / 2 ^ 51 :=
    div_le_div_of_nonneg_right (by linarith [div_nonneg hZ (by norm_num : (0 : ℝ) ≤ 2 ^ 1073)])
      (by norm_num)
  have : valueMag flo fhi / 2 ^ 1074 ≤ valueMag flo fhi / 2 ^ 1073 :=
    div_le_div_of_nonneg_left hZ (by norm_num) (by norm_num)
  have : (2 : ℝ) ^ 896 + 2 ^ 896 / 2 ^ 51 + 2 ^ 340 ≤ 2 ^ 898 := by norm_num
  linarith

/-- The arithmetic of the distance of the midpoint rule. -/
theorem mid_dist {N S Z Rm R Sw d1 d2 : ℝ} (hN0 : 0 ≤ N) (hN : N + 1 ≤ 2 ^ 29) (hS : 0 ≤ S)
    (hZ : 0 ≤ Z) (hRm : 0 ≤ Rm) (hR1 : Rm ≤ R) (hR2 : R ≤ Rm * (1 + 1 / 2 ^ 20) + N / 2 ^ 860)
    (hSw : Sw ≤ S + (S / 2 ^ 51 + Z / 2 ^ 1074))
    (hd1 : d1 ≤ (N + 1) * ((Sw + R) / 2 ^ 49 + 1 / 2 ^ 1071))
    (hd2 : d2 ≤ S / 2 ^ 51 + Z / 2 ^ 1074) :
    d1 + d2 + (R - Rm) ≤
      (N + 2) * ((S + 2 * Rm) / 2 ^ 48 + 1 / 2 ^ 1071) + Z / 2 ^ 1073 + Rm / 2 ^ 20 + N / 2 ^ 850 := by
  have hN1 : 0 ≤ N + 1 := by linarith
  have t1 : (N + 1) * (Sw + R) ≤
      (N + 1) * (S + (S / 2 ^ 51 + Z / 2 ^ 1074) + (Rm * (1 + 1 / 2 ^ 20) + N / 2 ^ 860)) :=
    mul_le_mul_of_nonneg_left (by linarith) hN1
  have t2 : (N + 1) * Z ≤ 2 ^ 29 * Z := mul_le_mul_of_nonneg_right hN hZ
  have t3 : (N + 1) * N ≤ 2 ^ 29 * N := mul_le_mul_of_nonneg_right hN hN0
  have t4 : 0 ≤ (N + 1) * S := mul_nonneg hN1 hS
  have t5 : 0 ≤ (N + 1) * Rm := mul_nonneg hN1 hRm
  have e1 : (N + 1) * ((Sw + R) / 2 ^ 49 + 1 / 2 ^ 1071) =
      (N + 1) * (Sw + R) / 2 ^ 49 + (N + 1) / 2 ^ 1071 := by ring
  rw [e1] at hd1
  nlinarith

/-- **Distance of the midpoint rule.**  For fewer than `2^29` cells, `|a|`, `|b|`, and every
Lipschitz constant at most `2^100`, the ends of an accepted result lie within
`(N + 2) ((S + 2 Rm) 2^-48 + 2^-1071) + Z 2^-1073 + Rm 2^-20 + N 2^-850` of `panelLow - Rm` and
`panelHigh + Rm`, for `S = panelMag`, `Z = valueMag`, and `Rm = sampleRemainder`. -/
theorem integrateMidpoint_near {xs ts flo fhi lip : Array Float} {a b : Float}
    (h1 : xs.size < 2 ^ 64) (hn : flo.size < 2 ^ 29) (h3 : fhi.size < 2 ^ 64)
    (h4 : ts.size < 2 ^ 64) (h5 : lip.size < 2 ^ 64)
    (h : (integrateMidpoint xs ts flo fhi lip a b).status = 0)
    (ha : |value a.toBits| ≤ 2 ^ 100) (hb : |value b.toBits| ≤ 2 ^ 100)
    (hlip : ∀ i < flo.size, value lip[i]!.toBits ≤ 2 ^ 100) :
    let res := integrateMidpoint xs ts flo fhi lip a b
    let N := flo.size
    let S := panelMag xs flo fhi
    let Z := valueMag flo fhi
    let Rm := sampleRemainder xs ts lip flo.size
    let D := (N + 2) * ((S + 2 * Rm) / 2 ^ 48 + 1 / 2 ^ 1071) + Z / 2 ^ 1073 + Rm / 2 ^ 20 +
      N / 2 ^ 850
    |value res.lo.toBits - (panelLow xs flo - Rm)| ≤ D ∧
      |value res.hi.toBits - (panelHigh xs flo fhi + Rm)| ≤ D := by
  dsimp only
  have h2 : flo.size < 2 ^ 64 := hn.trans (by norm_num)
  obtain ⟨hV, e, -, -⟩ := midpoint_widths h1 h2 h3 h4 h5 h
  obtain ⟨-, -, hR1, hR2⟩ := remainder_close hn hV ha hb hlip
  obtain ⟨hv, hw, -⟩ := integrateMidpoint_accepted h
  have hw' := widthsOk_iff.mp hw
  rw [toNat_toUInt64 h2] at hw'
  have hs : (widthLo xs flo.size.toUInt64).size = flo.size := by
    rw [widthLo, LeanExe.Dialect.build_size, toNat_toUInt64 h2]
  have hs' : (widthHi xs flo.size.toUInt64).size < 2 ^ 64 := by
    rw [widthHi, LeanExe.Dialect.build_size, toNat_toUInt64 h2]; exact h2
  rw [e] at h ⊢
  obtain ⟨dl, dh⟩ := weightedSum_near (by rw [hs]; exact hn) hs' h2 h3 h
  obtain ⟨wl, wu⟩ := widths_ends_near h2 hV.1 hw'
  have hM := widths_mag_le h2 hV.1 hw'
  set W1 := widthLo xs flo.size.toUInt64
  set W2 := widthHi xs flo.size.toUInt64
  set R := value (remainderSum xs ts lip flo.size.toUInt64).value.toBits
  dsimp only at wl wu hM
  rw [hs] at dl dh wl wu hM
  have hS := panelMag_nonneg hV.1
  have hZ := valueMag_nonneg flo fhi
  have hRm := sampleRemainder_nonneg hV
  have hN0 : (0 : ℝ) ≤ flo.size := Nat.cast_nonneg _
  have hN : (flo.size : ℝ) + 1 ≤ 2 ^ 29 := by
    have : (flo.size : ℝ) < 2 ^ 29 := by exact_mod_cast hn
    have : (flo.size : ℝ) + 1 ≤ 2 ^ 29 := by
      have := Nat.succ_le_of_lt hn
      exact_mod_cast this
    exact this
  have hRR : 0 ≤ R - sampleRemainder xs ts lip flo.size := by linarith
  constructor
  · have k := mid_dist hN0 hN hS hZ hRm hR1 hR2 hM dl wl
    have x1 := abs_le.mp (le_refl |value (weightedSum W1 W2 flo fhi
      (remainderSum xs ts lip flo.size.toUInt64).value).lo.toBits -
      (sumLow (vec flo.size W1) (vec flo.size W2) (vec flo.size flo) (vec flo.size fhi) - R)|)
    have x2 := abs_le.mp (le_refl |sumLow (vec flo.size W1) (vec flo.size W2) (vec flo.size flo)
      (vec flo.size fhi) - panelLow xs flo|)
    rw [abs_le]
    constructor <;> linarith
  · have k := mid_dist hN0 hN hS hZ hRm hR1 hR2 hM dh wu
    have x1 := abs_le.mp (le_refl |value (weightedSum W1 W2 flo fhi
      (remainderSum xs ts lip flo.size.toUInt64).value).hi.toBits -
      (sumHigh (vec flo.size W1) (vec flo.size W2) (vec flo.size flo) (vec flo.size fhi) + R)|)
    have x2 := abs_le.mp (le_refl |sumHigh (vec flo.size W1) (vec flo.size W2) (vec flo.size flo)
      (vec flo.size fhi) - panelHigh xs flo fhi|)
    rw [abs_le]
    constructor <;> linarith

end Library.Numerics.Integration
