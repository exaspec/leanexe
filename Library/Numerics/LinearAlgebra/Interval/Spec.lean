module

public import Mathlib.Data.Matrix.Mul
public import Mathlib.Order.Interval.Set.Basic
public import CodeLib.IEEE64.Roundoff

@[expose] public section

/-!
The real specification of the interval dot product.  The arrays of binary64 words `w`, `lo`, and
`hi` denote the vectors `vec n w`, `vec n lo`, and `vec n hi` of `Fin n → ℝ`, and the inputs that
the program admits are the box `Set.Icc (vec n lo) (vec n hi)` of the pointwise order.  The image
of the box under `z ↦ w ⬝ᵥ z` is the interval from `lowerEnd` to `upperEnd`, which take each
weight's product with the end of its interval that makes the product smallest or largest
(`image_dot_box`).
-/

namespace Library.Numerics.LinearAlgebra.Interval

open CodeLib.IEEE64 (value Finite)

/-- The real values of the first `n` elements of `xs`. -/
noncomputable def vec (n : ℕ) (xs : Array Float) : Fin n → ℝ := fun i => value xs[i.val]!.toBits

/-- Valid input: `lo` and `hi` have the length of `w`, every element is finite, and the value of
`lo[i]` is at most the value of `hi[i]`. -/
def Valid (w lo hi : Array Float) : Prop :=
  lo.size = w.size ∧ hi.size = w.size ∧
    ∀ i < w.size, Finite w[i]!.toBits ∧ Finite lo[i]!.toBits ∧ Finite hi[i]!.toBits ∧
      value lo[i]!.toBits ≤ value hi[i]!.toBits

/-- The smallest value of `w ⬝ᵥ z` for `l ≤ z ≤ u`: each weight times its lower end when the
weight is not negative and times its upper end otherwise. -/
noncomputable def lowerEnd {n : ℕ} (w l u : Fin n → ℝ) : ℝ :=
  ∑ i, w i * (if 0 ≤ w i then l i else u i)

/-- The largest value of `w ⬝ᵥ z` for `l ≤ z ≤ u`. -/
noncomputable def upperEnd {n : ℕ} (w l u : Fin n → ℝ) : ℝ :=
  ∑ i, w i * (if 0 ≤ w i then u i else l i)

/-- `Σᵢ |wᵢ| max(|lᵢ|, |uᵢ|)`, a bound on every product of a weight and a point of its interval. -/
noncomputable def magnitude {n : ℕ} (w l u : Fin n → ℝ) : ℝ :=
  ∑ i, |w i| * max |l i| |u i|

/-- The products of a weight with the ends of an interval bound its products with the interval's
points. -/
theorem mul_sel {w l u z : ℝ} (hl : l ≤ z) (hu : z ≤ u) :
    w * (if 0 ≤ w then l else u) ≤ w * z ∧ w * z ≤ w * (if 0 ≤ w then u else l) := by
  split_ifs with hw
  · exact ⟨mul_le_mul_of_nonneg_left hl hw, mul_le_mul_of_nonneg_left hu hw⟩
  · have hw' : w ≤ 0 := le_of_lt (not_le.mp hw)
    exact ⟨mul_le_mul_of_nonpos_left hu hw', mul_le_mul_of_nonpos_left hl hw'⟩

theorem lowerEnd_le {n : ℕ} {w l u z : Fin n → ℝ} (hz : z ∈ Set.Icc l u) :
    lowerEnd w l u ≤ w ⬝ᵥ z :=
  Finset.sum_le_sum fun i _ => (mul_sel (hz.1 i) (hz.2 i)).1

theorem le_upperEnd {n : ℕ} {w l u z : Fin n → ℝ} (hz : z ∈ Set.Icc l u) :
    w ⬝ᵥ z ≤ upperEnd w l u :=
  Finset.sum_le_sum fun i _ => (mul_sel (hz.1 i) (hz.2 i)).2

/-- The point of the box at which `w ⬝ᵥ z` is smallest. -/
noncomputable def lowPoint {n : ℕ} (w l u : Fin n → ℝ) : Fin n → ℝ :=
  fun i => if 0 ≤ w i then l i else u i

/-- The point of the box at which `w ⬝ᵥ z` is largest. -/
noncomputable def highPoint {n : ℕ} (w l u : Fin n → ℝ) : Fin n → ℝ :=
  fun i => if 0 ≤ w i then u i else l i

theorem lowPoint_mem {n : ℕ} {w l u : Fin n → ℝ} (h : l ≤ u) : lowPoint w l u ∈ Set.Icc l u := by
  refine ⟨fun i => ?_, fun i => ?_⟩ <;> unfold lowPoint <;> split_ifs <;> simp [h i]

theorem highPoint_mem {n : ℕ} {w l u : Fin n → ℝ} (h : l ≤ u) : highPoint w l u ∈ Set.Icc l u := by
  refine ⟨fun i => ?_, fun i => ?_⟩ <;> unfold highPoint <;> split_ifs <;> simp [h i]

theorem dot_lowPoint {n : ℕ} (w l u : Fin n → ℝ) : w ⬝ᵥ lowPoint w l u = lowerEnd w l u := rfl

theorem dot_highPoint {n : ℕ} (w l u : Fin n → ℝ) : w ⬝ᵥ highPoint w l u = upperEnd w l u := rfl

theorem lowerEnd_le_upperEnd {n : ℕ} {w l u : Fin n → ℝ} (h : l ≤ u) :
    lowerEnd w l u ≤ upperEnd w l u :=
  (lowerEnd_le (lowPoint_mem (w := w) h)).trans (le_upperEnd (lowPoint_mem h))

/-- **The exact range.**  For `l ≤ u`, the values of `w ⬝ᵥ z` over the box `l ≤ z ≤ u` form the
interval from `lowerEnd w l u` to `upperEnd w l u`: both ends are attained, and every value
between them is the value at a point of the segment from `lowPoint` to `highPoint`. -/
theorem image_dot_box {n : ℕ} (w l u : Fin n → ℝ) (h : l ≤ u) :
    (fun z => w ⬝ᵥ z) '' Set.Icc l u = Set.Icc (lowerEnd w l u) (upperEnd w l u) := by
  ext t
  constructor
  · rintro ⟨z, hz, rfl⟩
    exact ⟨lowerEnd_le hz, le_upperEnd hz⟩
  · rintro ⟨h1, h2⟩
    set a := lowPoint w l u
    set b := highPoint w l u
    have ha := lowPoint_mem (w := w) h
    have hb := highPoint_mem (w := w) h
    rcases eq_or_lt_of_le (h1.trans h2) with he | hlt
    · exact ⟨a, ha, show w ⬝ᵥ lowPoint w l u = t by rw [dot_lowPoint]; linarith⟩
    · set θ := (t - lowerEnd w l u) / (upperEnd w l u - lowerEnd w l u)
      have hθ0 : 0 ≤ θ := div_nonneg (by linarith) (by linarith)
      have hθ1 : θ ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
      refine ⟨fun i => (1 - θ) * a i + θ * b i, ⟨fun i => ?_, fun i => ?_⟩, ?_⟩
      · have := ha.1 i
        have := hb.1 i
        nlinarith
      · have := ha.2 i
        have := hb.2 i
        nlinarith
      · have e : (w ⬝ᵥ fun i => (1 - θ) * a i + θ * b i) =
            (1 - θ) * (w ⬝ᵥ a) + θ * (w ⬝ᵥ b) := by
          simp only [dotProduct, Finset.mul_sum, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun i _ => by ring
        show (w ⬝ᵥ fun i => (1 - θ) * a i + θ * b i) = t
        rw [e, dot_lowPoint, dot_highPoint]
        have hne : upperEnd w l u - lowerEnd w l u ≠ 0 := by linarith
        simp only [θ]
        field_simp
        ring

end Library.Numerics.LinearAlgebra.Interval
