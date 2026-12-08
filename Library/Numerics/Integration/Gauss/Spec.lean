module

public import Library.Numerics.Integration.Gauss.Kernel
public import Library.Numerics.Integration.Spec

@[expose] public section

/-!
The specification of the two-point Gauss–Legendre rule on a mesh.  `ValidGauss` is valid input:
a mesh of `[a, b]` with `N` cells, a finite ordered interval for each of the `2N` nodes, and a
finite bound `m4[i] ≥ 0` for each cell.  `GaussBounds f` is the premise on the integrand: on each
cell of positive length, `f` has four derivatives on the open cell, continuous on the closed cell,
the fourth at most `m4[i]` in magnitude, and its values at the exact nodes lie in the nodes'
intervals.  `gauss_mesh` sums the cells' remainders: the integral lies within
`Σᵢ Mᵢ hᵢ⁵ / 4320` of `Σᵢ hᵢ (y₁ᵢ + y₂ᵢ)/2` for some values `y₁ᵢ`, `y₂ᵢ` in the nodes' intervals.
-/

namespace Library.Numerics.Integration.Gauss

open Library.Numerics.Integration
open CodeLib.IEEE64 (value Finite)
open MeasureTheory Set

/-- Valid input of the rule. -/
def ValidGauss (xs flo fhi m4 : Array Float) (a b : Float) : Prop :=
  m4.size < 2 ^ 32 ∧ xs.size = m4.size + 1 ∧ flo.size = 2 * m4.size ∧ fhi.size = 2 * m4.size ∧
    ValidNodes xs a b ∧
    (∀ j < 2 * m4.size, Finite flo[j]!.toBits ∧ Finite fhi[j]!.toBits ∧
      value flo[j]!.toBits ≤ value fhi[j]!.toBits) ∧
    ∀ i < m4.size, Finite m4[i]!.toBits ∧ 0 ≤ value m4[i]!.toBits

/-- On each cell of positive length, `f` lies in the intervals of the cell's two nodes at the exact
nodes, and `f` has four derivatives on the open cell, continuous on the closed cell, the fourth at
most `m4[i]` in magnitude. -/
def GaussBounds (f : ℝ → ℝ) (xs flo fhi m4 : Array Float) : Prop :=
  ∀ i < m4.size, node xs i < node xs (i + 1) →
    (value flo[2 * i]!.toBits ≤ f (node1 (node xs i) (node xs (i + 1))) ∧
      f (node1 (node xs i) (node xs (i + 1))) ≤ value fhi[2 * i]!.toBits) ∧
    (value flo[2 * i + 1]!.toBits ≤ f (node2 (node xs i) (node xs (i + 1))) ∧
      f (node2 (node xs i) (node xs (i + 1))) ≤ value fhi[2 * i + 1]!.toBits) ∧
    ∃ f1 f2 f3 f4 : ℝ → ℝ, Smooth4 f f1 f2 f3 f4 (node xs i) (node xs (i + 1)) ∧
      ∀ t ∈ Icc (node xs i) (node xs (i + 1)), |f4 t| ≤ value m4[i]!.toBits

/-- `Σᵢ m4[i] hᵢ⁵ / 4320` over the first `n` cells, the rule's remainder. -/
noncomputable def gaussRemainderReal (xs m4 : Array Float) (n : ℕ) : ℝ :=
  ∑ i ∈ Finset.range n, value m4[i]!.toBits * width xs i ^ 5 / 4320

/-- The larger magnitude `max(|flo[j]|, |fhi[j]|)` of the ends of node `j`'s interval. -/
noncomputable def nodeMag (flo fhi : Array Float) (j : ℕ) : ℝ :=
  max |value flo[j]!.toBits| |value fhi[j]!.toBits|

/-- `Σᵢ hᵢ (flo[2i] + flo[2i+1]) / 2` over the first `n` cells: the rule on the lower ends of the
node intervals. -/
noncomputable def gaussLow (xs flo : Array Float) (n : ℕ) : ℝ :=
  ∑ i ∈ Finset.range n,
    width xs i * ((value flo[2 * i]!.toBits + value flo[2 * i + 1]!.toBits) / 2)

/-- `Σᵢ hᵢ (fhi[2i] + fhi[2i+1]) / 2` over the first `n` cells: the rule on the upper ends of the
node intervals. -/
noncomputable def gaussHigh (xs fhi : Array Float) (n : ℕ) : ℝ :=
  ∑ i ∈ Finset.range n,
    width xs i * ((value fhi[2 * i]!.toBits + value fhi[2 * i + 1]!.toBits) / 2)

/-- `Σᵢ hᵢ (nodeMag (2i) + nodeMag (2i+1)) / 2` over the first `n` cells, the magnitude of the
rule. -/
noncomputable def gaussMag (xs flo fhi : Array Float) (n : ℕ) : ℝ :=
  ∑ i ∈ Finset.range n,
    width xs i * ((nodeMag flo fhi (2 * i) + nodeMag flo fhi (2 * i + 1)) / 2)

/-- `Σᵢ (nodeMag (2i) + nodeMag (2i+1)) / 2` over the first `n` cells, the magnitudes of the
averages without the widths. -/
noncomputable def gaussValueMag (flo fhi : Array Float) (n : ℕ) : ℝ :=
  ∑ i ∈ Finset.range n, (nodeMag flo fhi (2 * i) + nodeMag flo fhi (2 * i + 1)) / 2

/-- The distance of an accepted result's ends from `gaussLow - R` and `gaussHigh + R`, for the `N`
cells of `m4`, `S = gaussMag`, `Z = gaussValueMag`, and `R = gaussRemainderReal`:
`(N + 2) ((S + 2R) 2^-48 + 2^-1070) + Z 2^-1072 + R 2^-20 + N 2^-550`. -/
noncomputable def gaussDist (xs flo fhi m4 : Array Float) : ℝ :=
  (m4.size + 2) * ((gaussMag xs flo fhi m4.size + 2 * gaussRemainderReal xs m4 m4.size) / 2 ^ 48 +
      1 / 2 ^ 1070) + gaussValueMag flo fhi m4.size / 2 ^ 1072 +
    gaussRemainderReal xs m4 m4.size / 2 ^ 20 + m4.size / 2 ^ 550

/-- **The rule on a mesh.**  For nondecreasing points, nonnegative bounds `M`, and `f` that on
each cell of positive length lies in `[lo1 i, hi1 i]` at the first node and in `[lo2 i, hi2 i]` at
the second and meets `Smooth4` with `|f⁗| ≤ M i`, `f` is integrable over `[x 0, x n]`, and its
integral lies within `Σᵢ Mᵢ hᵢ⁵ / 4320` of `Σᵢ hᵢ (y₁ᵢ + y₂ᵢ)/2` for some `y₁ᵢ`, `y₂ᵢ` in the
intervals. -/
theorem gauss_mesh {f : ℝ → ℝ} {x lo1 hi1 lo2 hi2 M : ℕ → ℝ} {n : ℕ}
    (hx : ∀ i < n, x i ≤ x (i + 1)) (hM : ∀ i < n, 0 ≤ M i)
    (hlh : ∀ i < n, lo1 i ≤ hi1 i ∧ lo2 i ≤ hi2 i)
    (hb : ∀ i < n, x i < x (i + 1) →
      (lo1 i ≤ f (node1 (x i) (x (i + 1))) ∧ f (node1 (x i) (x (i + 1))) ≤ hi1 i) ∧
      (lo2 i ≤ f (node2 (x i) (x (i + 1))) ∧ f (node2 (x i) (x (i + 1))) ≤ hi2 i) ∧
      ∃ f1 f2 f3 f4 : ℝ → ℝ, Smooth4 f f1 f2 f3 f4 (x i) (x (i + 1)) ∧
        ∀ t ∈ Icc (x i) (x (i + 1)), |f4 t| ≤ M i) :
    IntervalIntegrable f volume (x 0) (x n) ∧
      ∃ y1 y2 : ℕ → ℝ, (∀ i < n, (lo1 i ≤ y1 i ∧ y1 i ≤ hi1 i) ∧ (lo2 i ≤ y2 i ∧ y2 i ≤ hi2 i)) ∧
        |(∫ s in x 0..x n, f s) -
            ∑ i ∈ Finset.range n, (x (i + 1) - x i) * ((y1 i + y2 i) / 2)| ≤
          ∑ i ∈ Finset.range n, M i * (x (i + 1) - x i) ^ 5 / 4320 := by
  have hcell : ∀ i < n, IntervalIntegrable f volume (x i) (x (i + 1)) := fun i hi => by
    rcases (hx i hi).eq_or_lt with he | hlt
    · rw [he]
    · obtain ⟨-, -, f1, f2, f3, f4, hs, -⟩ := hb i hi hlt
      exact hs.1.intervalIntegrable_of_Icc (hx i hi)
  have cell : ∀ i, ∃ p : ℝ × ℝ, i < n → ((lo1 i ≤ p.1 ∧ p.1 ≤ hi1 i) ∧ (lo2 i ≤ p.2 ∧ p.2 ≤ hi2 i)) ∧
      |(∫ s in x i..x (i + 1), f s) - (x (i + 1) - x i) * ((p.1 + p.2) / 2)| ≤
        M i * (x (i + 1) - x i) ^ 5 / 4320 := fun i => by
    by_cases hi : i < n
    · rcases (hx i hi).eq_or_lt with he | hlt
      · refine ⟨(lo1 i, lo2 i), fun _ => ⟨⟨⟨le_rfl, (hlh i hi).1⟩, ⟨le_rfl, (hlh i hi).2⟩⟩, ?_⟩⟩
        rw [he, intervalIntegral.integral_same, sub_self, zero_mul, sub_zero, abs_zero]
        simp
      · obtain ⟨h1, h2, f1, f2, f3, f4, hs, hM4⟩ := hb i hi hlt
        refine ⟨(f (node1 (x i) (x (i + 1))), f (node2 (x i) (x (i + 1)))), fun _ => ⟨⟨h1, h2⟩, ?_⟩⟩
        have := gauss2_remainder (hx i hi) hs hM4
        unfold gauss2 at this
        convert this using 3
        ring
    · exact ⟨(0, 0), fun h => absurd h hi⟩
  choose p hp using cell
  refine ⟨IntervalIntegrable.trans_iterate hcell, fun i => (p i).1, fun i => (p i).2,
    fun i hi => (hp i hi).1, ?_⟩
  rw [← intervalIntegral.sum_integral_adjacent_intervals (a := x) (n := n) hcell,
    ← Finset.sum_sub_distrib]
  exact (Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum fun i hi => (hp i (Finset.mem_range.mp hi)).2)

end Library.Numerics.Integration.Gauss
