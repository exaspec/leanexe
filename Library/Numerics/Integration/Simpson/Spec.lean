module

public import Library.Numerics.Integration.Simpson.Rule
public import Library.Numerics.Integration.Spec

@[expose] public section

/-!
The specification of Simpson's rule on a mesh.  The mesh `xs` gives the points `node xs i` and the
widths `width xs i` of the panel integrator, and `mid xs i` is the exact midpoint of cell `i`, a
real number.
`ValidSimpson` states the input checks: a valid mesh of `[a, b]` with one finite ordered interval
`[mlo[i], mhi[i]]` for each cell, one `[vlo[i], vhi[i]]` for each point, and a finite bound
`d4[i] ≥ 0` for each cell.  `SimpsonBounds f` states the premise on the integrand: `f` at each
point in its interval, `f` at each exact midpoint in its interval, and `Smooth4 f` on each cell of
positive length with the bound `d4[i]`.  `ruleLow` and `ruleHigh` are the least and greatest
values of the composite rule that the intervals allow, and `ruleError` is the remainder bound
`Σᵢ d4[i] hᵢ⁵ / 2880`, so the integral lies in `[ruleLow - ruleError, ruleHigh + ruleError]`
(`integral_mem_rule`).
-/

namespace Library.Numerics.Integration.Simpson

open CodeLib.IEEE64 (value Finite)
open Library.Numerics.Integration (node width ValidMesh ValidNodes)
open MeasureTheory Set

/-- The exact midpoint of cell `i` of the mesh `xs`. -/
noncomputable def mid (xs : Array Float) (i : ℕ) : ℝ := (node xs i + node xs (i + 1)) / 2

/-- Valid input of Simpson's rule: `xs` is a mesh of `[a, b]` with `mlo.size` cells and finite
ordered intervals `[mlo[i], mhi[i]]`, `vlo` and `vhi` hold a finite ordered interval for each
point, and `d4` a finite bound that is not negative for each cell. -/
def ValidSimpson (xs vlo vhi mlo mhi d4 : Array Float) (a b : Float) : Prop :=
  ValidMesh xs mlo mhi a b ∧ vlo.size = xs.size ∧ vhi.size = xs.size ∧ d4.size = mlo.size ∧
    (∀ i < xs.size, Finite vlo[i]!.toBits ∧ Finite vhi[i]!.toBits ∧
      value vlo[i]!.toBits ≤ value vhi[i]!.toBits) ∧
    ∀ i < mlo.size, Finite d4[i]!.toBits ∧ 0 ≤ value d4[i]!.toBits

/-- The premise on the integrand: `f(xᵢ)` in `[vlo[i], vhi[i]]` at each point, `f(mᵢ)` in
`[mlo[i], mhi[i]]` at the exact midpoint of each cell, and `Smooth4 f` with the bound `d4[i]` on
each cell of positive length. -/
def SimpsonBounds (f : ℝ → ℝ) (xs vlo vhi mlo mhi d4 : Array Float) : Prop :=
  (∀ i < xs.size, value vlo[i]!.toBits ≤ f (node xs i) ∧ f (node xs i) ≤ value vhi[i]!.toBits) ∧
  (∀ i < mlo.size, value mlo[i]!.toBits ≤ f (mid xs i) ∧ f (mid xs i) ≤ value mhi[i]!.toBits) ∧
  ∀ i < mlo.size, node xs i < node xs (i + 1) →
    Smooth4 f (node xs i) (node xs (i + 1)) (value d4[i]!.toBits)

/-- `Σᵢ hᵢ/6 (vlo[i] + 4 mlo[i] + vlo[i+1])`, the least value of the composite rule that the
intervals allow. -/
noncomputable def ruleLow (xs vlo mlo : Array Float) : ℝ :=
  ∑ i ∈ Finset.range mlo.size, width xs i / 6 *
    (value vlo[i]!.toBits + 4 * value mlo[i]!.toBits + value vlo[i + 1]!.toBits)

/-- `Σᵢ hᵢ/6 (vhi[i] + 4 mhi[i] + vhi[i+1])`, the greatest value of the composite rule that the
intervals allow, over the `mhi.size` cells. -/
noncomputable def ruleHigh (xs vhi mhi : Array Float) : ℝ :=
  ∑ i ∈ Finset.range mhi.size, width xs i / 6 *
    (value vhi[i]!.toBits + 4 * value mhi[i]!.toBits + value vhi[i + 1]!.toBits)

/-- `Σᵢ d4[i] hᵢ⁵ / 2880`, the bound of the composite rule's remainder, over the `d4.size` cells. -/
noncomputable def ruleError (xs d4 : Array Float) : ℝ :=
  ∑ i ∈ Finset.range d4.size, value d4[i]!.toBits * width xs i ^ 5 / 2880

/-- The larger magnitude of the ends of interval `i` of `lo` and `hi`. -/
noncomputable def endMag (lo hi : Array Float) (i : ℕ) : ℝ :=
  max |value lo[i]!.toBits| |value hi[i]!.toBits|

/-- `Kᵢ = mᵢ + 4 m'ᵢ + mᵢ₊₁` for the magnitudes `mᵢ` of the intervals at the points and `m'ᵢ` of the
interval at the midpoint: six times a bound of the rule's value on cell `i`. -/
noncomputable def cellMag (vlo vhi mlo mhi : Array Float) (i : ℕ) : ℝ :=
  endMag vlo vhi i + 4 * endMag mlo mhi i + endMag vlo vhi (i + 1)

/-- `Σᵢ hᵢ Kᵢ`, the magnitude of the composite rule. -/
noncomputable def ruleMag (xs vlo vhi mlo mhi : Array Float) : ℝ :=
  ∑ i ∈ Finset.range mlo.size, width xs i * cellMag vlo vhi mlo mhi i

/-- `Σᵢ Kᵢ`, the magnitudes of the cells' values without the widths. -/
noncomputable def valMag (vlo vhi mlo mhi : Array Float) : ℝ :=
  ∑ i ∈ Finset.range mlo.size, cellMag vlo vhi mlo mhi i

/-- The limits of the distance and acceptance clauses: `|a|`, `|b|`, and every bound `d4[i]` at
most `2^100`, and every interval's ends at most `2^700` in magnitude. -/
def SimpsonLimits (xs vlo vhi mlo mhi d4 : Array Float) (a b : Float) : Prop :=
  |value a.toBits| ≤ 2 ^ 100 ∧ |value b.toBits| ≤ 2 ^ 100 ∧
    (∀ i < mlo.size, value d4[i]!.toBits ≤ 2 ^ 100) ∧ (∀ i < xs.size, endMag vlo vhi i ≤ 2 ^ 700) ∧
    ∀ i < mlo.size, endMag mlo mhi i ≤ 2 ^ 700

theorem width_nonneg {xs vlo vhi mlo mhi d4 : Array Float} {a b : Float}
    (hV : ValidSimpson xs vlo vhi mlo mhi d4 a b) {i : ℕ} (hi : i < mlo.size) :
    0 ≤ width xs i :=
  Library.Numerics.Integration.width_nonneg hV.1 hi

theorem ruleError_nonneg {xs vlo vhi mlo mhi d4 : Array Float} {a b : Float}
    (hV : ValidSimpson xs vlo vhi mlo mhi d4 a b) : 0 ≤ ruleError xs d4 :=
  Finset.sum_nonneg fun i hi => by
    have hi' : i < mlo.size := by rw [← hV.2.2.2.1]; exact Finset.mem_range.mp hi
    have := (hV.2.2.2.2.2 i hi').2
    have := width_nonneg hV hi'
    positivity

/-- **The integral and the composite rule.**  For valid input and `f` with `SimpsonBounds`, the
integral over `[a, b]` is within `ruleError` of the composite rule `Σᵢ rule f xᵢ xᵢ₊₁`, which lies in
`[ruleLow, ruleHigh]`. -/
theorem integral_near_rule {xs vlo vhi mlo mhi d4 : Array Float} {a b : Float}
    (hV : ValidSimpson xs vlo vhi mlo mhi d4 a b) {f : ℝ → ℝ}
    (hf : SimpsonBounds f xs vlo vhi mlo mhi d4) :
    |(∫ t in (value a.toBits)..(value b.toBits), f t) -
        ∑ i ∈ Finset.range mlo.size, rule f (node xs i) (node xs (i + 1))| ≤ ruleError xs d4 ∧
      ruleLow xs vlo mlo ≤ ∑ i ∈ Finset.range mlo.size, rule f (node xs i) (node xs (i + 1)) ∧
      ∑ i ∈ Finset.range mlo.size, rule f (node xs i) (node xs (i + 1)) ≤ ruleHigh xs vhi mhi := by
  obtain ⟨⟨hs, hfh, hN, -⟩, hvl, hvh, hd, -, -⟩ := hV
  obtain ⟨fv, fm, fs⟩ := hf
  have h0 : node xs 0 = value a.toBits := hN.2.2.2.2.1
  have hn : node xs mlo.size = value b.toBits := by
    rw [← hN.2.2.2.2.2.1, hs]; rfl
  have hx : ∀ i < mlo.size, node xs i ≤ node xs (i + 1) := fun i hi =>
    hN.2.2.2.2.2.2 i (by omega)
  have hm := simpson_mesh (f := f) (x := node xs) (M := fun i => value d4[i]!.toBits) hx fs
  rw [h0, hn] at hm
  refine ⟨by rw [ruleError, hd]; exact hm, ?_, ?_⟩
  · refine Finset.sum_le_sum fun i hi => ?_
    have hi' := Finset.mem_range.mp hi
    have hw : 0 ≤ node xs (i + 1) - node xs i := sub_nonneg.mpr (hx i hi')
    have h1 := (fv i (by omega)).1
    have h2 := (fm i hi').1
    have h3 := (fv (i + 1) (by omega)).1
    simp only [rule, mid, width] at h2 ⊢
    exact mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  · unfold ruleHigh
    rw [hfh]
    refine Finset.sum_le_sum fun i hi => ?_
    have hi' := Finset.mem_range.mp hi
    have hw : 0 ≤ node xs (i + 1) - node xs i := sub_nonneg.mpr (hx i hi')
    have h1 := (fv i (by omega)).2
    have h2 := (fm i hi').2
    have h3 := (fv (i + 1) (by omega)).2
    simp only [rule, mid, width] at h2 ⊢
    exact mul_le_mul_of_nonneg_left (by linarith) (by linarith)

/-- **The exact range.**  For valid input, the integral of every `f` with `SimpsonBounds` lies in
`[ruleLow - ruleError, ruleHigh + ruleError]`. -/
theorem integral_mem_rule {xs vlo vhi mlo mhi d4 : Array Float} {a b : Float}
    (hV : ValidSimpson xs vlo vhi mlo mhi d4 a b) {f : ℝ → ℝ}
    (hf : SimpsonBounds f xs vlo vhi mlo mhi d4) :
    ruleLow xs vlo mlo - ruleError xs d4 ≤ ∫ t in (value a.toBits)..(value b.toBits), f t ∧
      ∫ t in (value a.toBits)..(value b.toBits), f t ≤ ruleHigh xs vhi mhi + ruleError xs d4 := by
  obtain ⟨h1, h2, h3⟩ := integral_near_rule hV hf
  rw [abs_le] at h1
  constructor <;> linarith [h1.1, h1.2]

end Library.Numerics.Integration.Simpson
