module

public import Library.Numerics.Interval.ArithEncloses
public import LeanExe.Dialect.Lemmas
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

@[expose] public section

/-!
The specification of the panel integrator and the general structure of a panel enclosure, which
the Conjunction demo's `Demos.Conjunction.panel_of_core` and `Demos.Conjunction.panels_of_panel`
state for its own integrand.

A mesh `xs` of `n + 1` binary64 points from `a` to `b` gives the cells `[node xs i, node xs (i+1)]`,
and `CellBounds f xs flo fhi` states that `f` lies in `[flo[i], fhi[i]]` on each cell of positive
length.  Three facts give an enclosure of an integral.  On one cell where `f` lies in `[L, U]`,
the integral is the width times a number of `[L, U]` (`integral_eq_width_mul`).  Over a
nondecreasing sequence of points, the integral is the sum of the cells' integrals, and a cell of
length 0 contributes 0, so the integral is `Σᵢ hᵢ yᵢ` with each `yᵢ` in its cell's interval
(`mesh_mean`, the panel cover).  In interval arithmetic, an accepted product of an interval of the
width and an interval of `f` on the cell contains the cell's integral (`panel_contains`), and a
loop that adds such panels from the point 0 contains the integral over the union of the cells
(`loop_panels_contains`).
-/

namespace Library.Numerics.Integration

open CodeLib.IEEE64 (value Finite)
open Library.Numerics.Interval MeasureTheory

/-! ### The structure of a panel enclosure -/

/-- The integral over `[a, b]` of a function between `L` and `U` there is the width times a number
between `L` and `U`.  The statement and proof are those of `Demos.Conjunction.Model.integral_eq_width_mul`,
stated here for the library. -/
theorem integral_eq_width_mul {f : ℝ → ℝ} {a b L U : ℝ} (hab : a ≤ b)
    (hf : IntervalIntegrable f volume a b) (h : ∀ x ∈ Set.Icc a b, L ≤ f x ∧ f x ≤ U) :
    ∃ y, L ≤ y ∧ y ≤ U ∧ ∫ x in a..b, f x = (b - a) * y := by
  rcases hab.eq_or_lt with rfl | hlt
  · obtain ⟨h1, h2⟩ := h a ⟨le_rfl, le_rfl⟩
    exact ⟨L, le_rfl, h1.trans h2, by simp⟩
  · have hpos : 0 < b - a := sub_pos.mpr hlt
    have hL : (b - a) * L ≤ ∫ x in a..b, f x := by
      have hm := intervalIntegral.integral_mono_on hab
        (continuous_const.intervalIntegrable a b) hf fun x hx => (h x hx).1
      simpa using hm
    have hU : ∫ x in a..b, f x ≤ (b - a) * U := by
      have hm := intervalIntegral.integral_mono_on hab hf
        (continuous_const.intervalIntegrable a b) fun x hx => (h x hx).2
      simpa using hm
    refine ⟨(∫ x in a..b, f x) / (b - a), ?_, ?_, ?_⟩
    · rw [le_div_iff₀ hpos]
      linarith
    · rw [div_le_iff₀ hpos]
      linarith
    · field_simp

/-- The points of a nondecreasing sequence of `n + 1` points lie between the first and the last. -/
theorem seq_mono {x : ℕ → ℝ} {n : ℕ} (hx : ∀ i < n, x i ≤ x (i + 1)) {i j : ℕ} (hij : i ≤ j)
    (hj : j ≤ n) : x i ≤ x j := by
  induction j with
  | zero => rw [Nat.le_zero.mp hij]
  | succ j ih =>
    rcases Nat.lt_or_ge i (j + 1) with h | h
    · exact (ih (by omega) (by omega)).trans (hx j (by omega))
    · rw [show i = j + 1 by omega]

/-- A function integrable over the whole range is integrable on each cell of a nondecreasing
sequence of points. -/
theorem cell_integrable {f : ℝ → ℝ} {x : ℕ → ℝ} {n : ℕ} (hx : ∀ i < n, x i ≤ x (i + 1))
    (hf : IntervalIntegrable f volume (x 0) (x n)) {i : ℕ} (hi : i < n) :
    IntervalIntegrable f volume (x i) (x (i + 1)) := by
  refine hf.mono_set ?_
  rw [Set.uIcc_of_le (hx i hi), Set.uIcc_of_le (seq_mono hx (Nat.zero_le n) le_rfl)]
  exact Set.Icc_subset_Icc (seq_mono hx (Nat.zero_le i) (by omega)) (seq_mono hx hi le_rfl)

/-- **The panel cover.**  For a nondecreasing sequence `x` of `n + 1` points and a function
integrable over `[x 0, x n]` that lies in `[lo i, hi i]` on each cell `[x i, x (i+1)]` of positive
length, with `lo i ≤ hi i`, the integral over `[x 0, x n]` is `Σᵢ (x (i+1) - x i) yᵢ` for some
`yᵢ` in `[lo i, hi i]`. -/
theorem mesh_mean {f : ℝ → ℝ} {x lo hi : ℕ → ℝ} {n : ℕ} (hx : ∀ i < n, x i ≤ x (i + 1))
    (hf : IntervalIntegrable f volume (x 0) (x n)) (hlh : ∀ i < n, lo i ≤ hi i)
    (hb : ∀ i < n, x i < x (i + 1) → ∀ t ∈ Set.Icc (x i) (x (i + 1)), lo i ≤ f t ∧ f t ≤ hi i) :
    ∃ y : ℕ → ℝ, (∀ i < n, lo i ≤ y i ∧ y i ≤ hi i) ∧
      ∫ t in x 0..x n, f t = ∑ i ∈ Finset.range n, (x (i + 1) - x i) * y i := by
  have cell : ∀ i, ∃ y, i < n → (lo i ≤ y ∧ y ≤ hi i) ∧
      ∫ t in x i..x (i + 1), f t = (x (i + 1) - x i) * y := fun i => by
    by_cases hi : i < n
    · rcases (hx i hi).eq_or_lt with he | hlt
      · refine ⟨lo i, fun _ => ⟨⟨le_rfl, hlh i hi⟩, ?_⟩⟩
        rw [he, intervalIntegral.integral_same, sub_self, zero_mul]
      · obtain ⟨y, h1, h2, h3⟩ := integral_eq_width_mul (hx i hi) (cell_integrable hx hf hi)
          (hb i hi hlt)
        exact ⟨y, fun _ => ⟨⟨h1, h2⟩, h3⟩⟩
    · exact ⟨0, fun h => absurd h hi⟩
  choose y hy using cell
  refine ⟨y, fun i hi => (hy i hi).1, ?_⟩
  rw [← intervalIntegral.sum_integral_adjacent_intervals (a := x) (n := n)
    fun k hk => cell_integrable hx hf hk]
  exact Finset.sum_congr rfl fun i hi => (hy i (Finset.mem_range.mp hi)).2

/-- **A panel.**  An accepted product of an interval `W` of the width `b - a` and an interval `C`
of `f` on `[a, b]` contains the integral of `f` over `[a, b]`, for `f` integrable there.  This is
the structure of `Demos.Conjunction.panel_of_core` for any integrand and any interval function. -/
theorem panel_contains {f : ℝ → ℝ} {a b : ℝ} {W C : Interval} (hab : a ≤ b)
    (hf : IntervalIntegrable f volume a b) (hW : W.status = 0 → Contains W (b - a))
    (hC : C.status = 0 → ∀ x ∈ Set.Icc a b, Contains C (f x)) (h : (mul W C).status = 0) :
    Contains (mul W C) (∫ x in a..b, f x) := by
  obtain ⟨s1, s2, hm⟩ := mul_sound h
  have hin := hC s2
  obtain ⟨y, hy1, hy2, hint⟩ := integral_eq_width_mul hab hf fun x hx =>
    ⟨(hin x hx).2.2.2.1, (hin x hx).2.2.2.2⟩
  have h0 := hin a ⟨le_rfl, hab⟩
  rw [hint]
  exact hm _ _ (hW s1) ⟨h0.1, h0.2.1, h0.2.2.1, hy1, hy2⟩

/-- **A loop of panels.**  The loop that adds the panels `P i` from the point 0 contains the
integral of `f` from `x 0` to `x n`, when every accepted panel `P k` contains the integral over
`[x k, x (k+1)]` and `f` is integrable on each of these.  This is the structure of
`Demos.Conjunction.panels_of_panel` for any panels and any points. -/
theorem loop_panels_contains {f : ℝ → ℝ} {x : ℕ → ℝ} {P : UInt64 → Interval} {n : UInt64}
    (hf : ∀ k < n.toNat, IntervalIntegrable f volume (x k) (x (k + 1)))
    (hP : ∀ k < n.toNat, (P (UInt64.ofNat k)).status = 0 →
      Contains (P (UInt64.ofNat k)) (∫ t in x k..x (k + 1), f t))
    (h : (LeanExe.loop n (point 0.0) fun i acc => add acc (P i)).status = 0) :
    Contains (LeanExe.loop n (point 0.0) fun i acc => add acc (P i))
      (∫ t in x 0..x n.toNat, f t) := by
  have key := LeanExe.Dialect.loop_induction (n := n) (init := point 0.0)
    (f := fun i acc => add acc (P i))
    (fun k acc => acc.status = 0 → Contains acc (∫ t in x 0..x k, f t))
    (fun hs => by
      rw [intervalIntegral.integral_same]
      have := (point_sound hs).2
      rwa [zero_lit_value.2] at this)
    (fun k acc hk ih hs => by
      obtain ⟨s1, s2, ha⟩ := add_sound hs
      have hsum := ha _ _ (ih s1) (hP k hk s2)
      rwa [intervalIntegral.integral_add_adjacent_intervals
        (IntervalIntegrable.trans_iterate fun j hj => hf j (by omega)) (hf k hk)] at hsum)
  exact key h

/-! ### The mesh -/

/-- Point `i` of the mesh `xs`. -/
noncomputable def node (xs : Array Float) (i : ℕ) : ℝ := value xs[i]!.toBits

/-- The width of cell `i`. -/
noncomputable def width (xs : Array Float) (i : ℕ) : ℝ := node xs (i + 1) - node xs i

/-- `xs` is a mesh of `[a, b]`: at least one point, `a`, `b`, and every point finite, the first
point of the value of `a`, the last of the value of `b`, and each point at most the next. -/
def ValidNodes (xs : Array Float) (a b : Float) : Prop :=
  0 < xs.size ∧ Finite a.toBits ∧ Finite b.toBits ∧ (∀ i < xs.size, Finite xs[i]!.toBits) ∧
    node xs 0 = value a.toBits ∧ node xs (xs.size - 1) = value b.toBits ∧
    ∀ i, i + 1 < xs.size → node xs i ≤ node xs (i + 1)

/-- Valid input of the panel integrator: `xs` is a mesh of `[a, b]` with one point more than `flo`,
`fhi` has the length of `flo`, and each cell's interval `[flo[i], fhi[i]]` has finite, ordered
ends. -/
def ValidMesh (xs flo fhi : Array Float) (a b : Float) : Prop :=
  xs.size = flo.size + 1 ∧ fhi.size = flo.size ∧ ValidNodes xs a b ∧
    ∀ i < flo.size, Finite flo[i]!.toBits ∧ Finite fhi[i]!.toBits ∧
      value flo[i]!.toBits ≤ value fhi[i]!.toBits

/-- `f` lies in `[flo[i], fhi[i]]` on each closed cell of positive length, for the `flo.size` cells
of the mesh `xs`. -/
def CellBounds (f : ℝ → ℝ) (xs flo fhi : Array Float) : Prop :=
  ∀ i < flo.size, node xs i < node xs (i + 1) → ∀ x ∈ Set.Icc (node xs i) (node xs (i + 1)),
    value flo[i]!.toBits ≤ f x ∧ f x ≤ value fhi[i]!.toBits

/-- `Σᵢ hᵢ flo[i]`, the least integral that the cells' intervals allow. -/
noncomputable def panelLow (xs flo : Array Float) : ℝ :=
  ∑ i ∈ Finset.range flo.size, width xs i * value flo[i]!.toBits

/-- `Σᵢ hᵢ fhi[i]`, the greatest integral that the cells' intervals allow, over the `flo.size`
cells. -/
noncomputable def panelHigh (xs flo fhi : Array Float) : ℝ :=
  ∑ i ∈ Finset.range flo.size, width xs i * value fhi[i]!.toBits

/-- `Σᵢ hᵢ max(|flo[i]|, |fhi[i]|)`, the magnitude of the sum. -/
noncomputable def panelMag (xs flo fhi : Array Float) : ℝ :=
  ∑ i ∈ Finset.range flo.size, width xs i * max |value flo[i]!.toBits| |value fhi[i]!.toBits|

/-- `Σᵢ max(|flo[i]|, |fhi[i]|)`, the magnitudes of the cells' intervals without the widths. -/
noncomputable def valueMag (flo fhi : Array Float) : ℝ :=
  ∑ i ∈ Finset.range flo.size, max |value flo[i]!.toBits| |value fhi[i]!.toBits|

theorem nodes_mono {xs : Array Float} {a b : Float} (hV : ValidNodes xs a b) :
    ∀ i < xs.size - 1, node xs i ≤ node xs (i + 1) :=
  fun i hi => hV.2.2.2.2.2.2 i (by omega)

theorem width_nonneg {xs flo fhi : Array Float} {a b : Float} (hV : ValidMesh xs flo fhi a b)
    {i : ℕ} (hi : i < flo.size) : 0 ≤ width xs i :=
  sub_nonneg.mpr (nodes_mono hV.2.2.1 i (by rw [hV.1]; omega))

/-- **The integral as a sum of panels.**  For valid input and `f` integrable over `[a, b]` within
the cells' intervals, `∫ₐᵇ f = Σᵢ hᵢ yᵢ` for some `yᵢ` in `[flo[i], fhi[i]]`. -/
theorem integral_panels {xs flo fhi : Array Float} {a b : Float} (hV : ValidMesh xs flo fhi a b)
    {f : ℝ → ℝ} (hf : IntervalIntegrable f volume (value a.toBits) (value b.toBits))
    (hc : CellBounds f xs flo fhi) :
    ∃ y : ℕ → ℝ, (∀ i < flo.size, value flo[i]!.toBits ≤ y i ∧ y i ≤ value fhi[i]!.toBits) ∧
      ∫ t in (value a.toBits)..(value b.toBits), f t =
        ∑ i ∈ Finset.range flo.size, width xs i * y i := by
  obtain ⟨hs, -, hN, hF⟩ := hV
  have h0 : node xs 0 = value a.toBits := hN.2.2.2.2.1
  have hn : node xs flo.size = value b.toBits := by
    rw [← hN.2.2.2.2.2.1, hs]; rfl
  rw [← h0, ← hn] at hf ⊢
  exact mesh_mean (fun i hi => hN.2.2.2.2.2.2 i (by omega)) hf
    (fun i hi => (hF i hi).2.2) hc

/-- **The exact range.**  For valid input, the integral of every `f` integrable over `[a, b]`
within the cells' intervals lies in `[panelLow, panelHigh]`. -/
theorem integral_mem_panels {xs flo fhi : Array Float} {a b : Float}
    (hV : ValidMesh xs flo fhi a b) {f : ℝ → ℝ}
    (hf : IntervalIntegrable f volume (value a.toBits) (value b.toBits))
    (hc : CellBounds f xs flo fhi) :
    panelLow xs flo ≤ ∫ t in (value a.toBits)..(value b.toBits), f t ∧
      ∫ t in (value a.toBits)..(value b.toBits), f t ≤ panelHigh xs flo fhi := by
  obtain ⟨y, hy, he⟩ := integral_panels hV hf hc
  rw [he]
  constructor
  · exact Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left
      (hy i (Finset.mem_range.mp hi)).1 (width_nonneg hV (Finset.mem_range.mp hi))
  · exact Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left
      (hy i (Finset.mem_range.mp hi)).2 (width_nonneg hV (Finset.mem_range.mp hi))

end Library.Numerics.Integration
