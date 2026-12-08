module

public import Library.Numerics.LinearAlgebra.Interval.Spec
public import Mathlib.Analysis.Convex.PathConnected
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Topology.Instances.Matrix

@[expose] public section

/-!
The real specification of certified weighted sums.  The weights `w` range over the box
`Set.Icc (vec n wlo) (vec n whi)` and the values `f` over `Set.Icc (vec n flo) (vec n fhi)`,
independently, and the sum is `w ⬝ᵥ f`.  For one term, the products `x y` with `x ∈ [a, b]` and
`y ∈ [c, d]` range over the interval from the smallest to the largest of the four corner products,
`prodLow` and `prodHigh`, and the sums over the two boxes range exactly over `[sumLow, sumHigh]`
(`image_wdot_box`).  Only `remainder_composition` concerns a quadrature rule: if a real `I`
lies within `R ≤ Rbar` of `w ⬝ᵥ f` for some weights and values of the boxes, every interval that
contains each real within `Rbar` of such a sum contains `I`.
-/

namespace Library.Numerics.LinearAlgebra.Interval.Contraction

open CodeLib.IEEE64 (value Finite)
open Library.Numerics.LinearAlgebra.Interval

/-- The smallest product `x y` for `x ∈ [a, b]` and `y ∈ [c, d]`: the smallest corner product. -/
noncomputable def prodLow (a b c d : ℝ) : ℝ := min (min (a * c) (a * d)) (min (b * c) (b * d))

/-- The largest product `x y` for `x ∈ [a, b]` and `y ∈ [c, d]`. -/
noncomputable def prodHigh (a b c d : ℝ) : ℝ := max (max (a * c) (a * d)) (max (b * c) (b * d))

/-- The smallest value of `w ⬝ᵥ f` over the boxes `wl ≤ w ≤ wh` and `fl ≤ f ≤ fh`. -/
noncomputable def sumLow {n : ℕ} (wl wh fl fh : Fin n → ℝ) : ℝ :=
  ∑ j, prodLow (wl j) (wh j) (fl j) (fh j)

/-- The largest value of `w ⬝ᵥ f` over the boxes. -/
noncomputable def sumHigh {n : ℕ} (wl wh fl fh : Fin n → ℝ) : ℝ :=
  ∑ j, prodHigh (wl j) (wh j) (fl j) (fh j)

/-- `Σⱼ max(|wlⱼ|, |whⱼ|) max(|flⱼ|, |fhⱼ|)`, a bound on every product of the boxes' terms. -/
noncomputable def sumMag {n : ℕ} (wl wh fl fh : Fin n → ℝ) : ℝ :=
  ∑ j, max |wl j| |wh j| * max |fl j| |fh j|

/-- Valid input of the weighted sum: `whi`, `flo`, and `fhi` have the length of `wlo`, every
element and the remainder `r` are finite, `r` is not negative, and the values of `wlo[j]` and
`flo[j]` are at most those of `whi[j]` and `fhi[j]`. -/
def ValidSum (wlo whi flo fhi : Array Float) (r : Float) : Prop :=
  whi.size = wlo.size ∧ flo.size = wlo.size ∧ fhi.size = wlo.size ∧ Finite r.toBits ∧
    0 ≤ value r.toBits ∧
    ∀ j < wlo.size, Finite wlo[j]!.toBits ∧ Finite whi[j]!.toBits ∧ Finite flo[j]!.toBits ∧
      Finite fhi[j]!.toBits ∧ value wlo[j]!.toBits ≤ value whi[j]!.toBits ∧
      value flo[j]!.toBits ≤ value fhi[j]!.toBits

/-! ### One product -/

theorem prodLow_le {a b c d x y : ℝ} (hx1 : a ≤ x) (hx2 : x ≤ b) (hy1 : c ≤ y) (hy2 : y ≤ d) :
    prodLow a b c d ≤ x * y := by
  have side : ∀ t, prodLow a b c d ≤ a * t → prodLow a b c d ≤ b * t →
      prodLow a b c d ≤ x * t := by
    intro t h1 h2
    rcases le_total 0 t with ht | ht
    · exact h1.trans (mul_le_mul_of_nonneg_right hx1 ht)
    · exact h2.trans (mul_le_mul_of_nonpos_right hx2 ht)
  have h11 : prodLow a b c d ≤ a * c := (min_le_left _ _).trans (min_le_left _ _)
  have h12 : prodLow a b c d ≤ a * d := (min_le_left _ _).trans (min_le_right _ _)
  have h21 : prodLow a b c d ≤ b * c := (min_le_right _ _).trans (min_le_left _ _)
  have h22 : prodLow a b c d ≤ b * d := (min_le_right _ _).trans (min_le_right _ _)
  rcases le_total 0 x with h | h
  · exact (side c h11 h21).trans (mul_le_mul_of_nonneg_left hy1 h)
  · exact (side d h12 h22).trans (mul_le_mul_of_nonpos_left hy2 h)

theorem le_prodHigh {a b c d x y : ℝ} (hx1 : a ≤ x) (hx2 : x ≤ b) (hy1 : c ≤ y) (hy2 : y ≤ d) :
    x * y ≤ prodHigh a b c d := by
  have side : ∀ t, a * t ≤ prodHigh a b c d → b * t ≤ prodHigh a b c d →
      x * t ≤ prodHigh a b c d := by
    intro t h1 h2
    rcases le_total 0 t with ht | ht
    · exact (mul_le_mul_of_nonneg_right hx2 ht).trans h2
    · exact (mul_le_mul_of_nonpos_right hx1 ht).trans h1
  have h11 : a * c ≤ prodHigh a b c d := (le_max_left _ _).trans (le_max_left _ _)
  have h12 : a * d ≤ prodHigh a b c d := (le_max_right _ _).trans (le_max_left _ _)
  have h21 : b * c ≤ prodHigh a b c d := (le_max_left _ _).trans (le_max_right _ _)
  have h22 : b * d ≤ prodHigh a b c d := (le_max_right _ _).trans (le_max_right _ _)
  rcases le_total 0 x with h | h
  · exact (mul_le_mul_of_nonneg_left hy2 h).trans (side d h12 h22)
  · exact (mul_le_mul_of_nonpos_left hy1 h).trans (side c h11 h21)

/-- The smallest corner product is a product of the intervals' points. -/
theorem exists_prodLow {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d) :
    ∃ x y, (a ≤ x ∧ x ≤ b) ∧ (c ≤ y ∧ y ≤ d) ∧ x * y = prodLow a b c d := by
  unfold prodLow
  rcases min_choice (min (a * c) (a * d)) (min (b * c) (b * d)) with h | h <;> rw [h]
  · rcases min_choice (a * c) (a * d) with h' | h' <;> rw [h']
    · exact ⟨a, c, ⟨le_rfl, hab⟩, ⟨le_rfl, hcd⟩, rfl⟩
    · exact ⟨a, d, ⟨le_rfl, hab⟩, ⟨hcd, le_rfl⟩, rfl⟩
  · rcases min_choice (b * c) (b * d) with h' | h' <;> rw [h']
    · exact ⟨b, c, ⟨hab, le_rfl⟩, ⟨le_rfl, hcd⟩, rfl⟩
    · exact ⟨b, d, ⟨hab, le_rfl⟩, ⟨hcd, le_rfl⟩, rfl⟩

/-- The largest corner product is a product of the intervals' points. -/
theorem exists_prodHigh {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d) :
    ∃ x y, (a ≤ x ∧ x ≤ b) ∧ (c ≤ y ∧ y ≤ d) ∧ x * y = prodHigh a b c d := by
  unfold prodHigh
  rcases max_choice (max (a * c) (a * d)) (max (b * c) (b * d)) with h | h <;> rw [h]
  · rcases max_choice (a * c) (a * d) with h' | h' <;> rw [h']
    · exact ⟨a, c, ⟨le_rfl, hab⟩, ⟨le_rfl, hcd⟩, rfl⟩
    · exact ⟨a, d, ⟨le_rfl, hab⟩, ⟨hcd, le_rfl⟩, rfl⟩
  · rcases max_choice (b * c) (b * d) with h' | h' <;> rw [h']
    · exact ⟨b, c, ⟨hab, le_rfl⟩, ⟨le_rfl, hcd⟩, rfl⟩
    · exact ⟨b, d, ⟨hab, le_rfl⟩, ⟨hcd, le_rfl⟩, rfl⟩

/-! ### The sum -/

theorem sumLow_le {n : ℕ} {wl wh fl fh w f : Fin n → ℝ} (hw : w ∈ Set.Icc wl wh)
    (hf : f ∈ Set.Icc fl fh) : sumLow wl wh fl fh ≤ w ⬝ᵥ f :=
  Finset.sum_le_sum fun j _ => prodLow_le (hw.1 j) (hw.2 j) (hf.1 j) (hf.2 j)

theorem le_sumHigh {n : ℕ} {wl wh fl fh w f : Fin n → ℝ} (hw : w ∈ Set.Icc wl wh)
    (hf : f ∈ Set.Icc fl fh) : w ⬝ᵥ f ≤ sumHigh wl wh fl fh :=
  Finset.sum_le_sum fun j _ => le_prodHigh (hw.1 j) (hw.2 j) (hf.1 j) (hf.2 j)

/-- `sumLow` is attained at a point of the boxes. -/
theorem exists_sumLow {n : ℕ} {wl wh fl fh : Fin n → ℝ} (hw : wl ≤ wh) (hf : fl ≤ fh) :
    ∃ w ∈ Set.Icc wl wh, ∃ f ∈ Set.Icc fl fh, w ⬝ᵥ f = sumLow wl wh fl fh := by
  choose x y hx hy hxy using fun j => exists_prodLow (hw j) (hf j)
  exact ⟨x, ⟨fun j => (hx j).1, fun j => (hx j).2⟩, y, ⟨fun j => (hy j).1, fun j => (hy j).2⟩,
    Finset.sum_congr rfl fun j _ => hxy j⟩

/-- `sumHigh` is attained at a point of the boxes. -/
theorem exists_sumHigh {n : ℕ} {wl wh fl fh : Fin n → ℝ} (hw : wl ≤ wh) (hf : fl ≤ fh) :
    ∃ w ∈ Set.Icc wl wh, ∃ f ∈ Set.Icc fl fh, w ⬝ᵥ f = sumHigh wl wh fl fh := by
  choose x y hx hy hxy using fun j => exists_prodHigh (hw j) (hf j)
  exact ⟨x, ⟨fun j => (hx j).1, fun j => (hx j).2⟩, y, ⟨fun j => (hy j).1, fun j => (hy j).2⟩,
    Finset.sum_congr rfl fun j _ => hxy j⟩

/-- **The exact range.**  For ordered boxes, the values of `w ⬝ᵥ f` over the weights of
`[wl, wh]` and the values of `[fl, fh]` form the interval `[sumLow, sumHigh]`: both ends are
attained at corners, and the image of the product of the boxes, a convex set, is connected. -/
theorem image_wdot_box {n : ℕ} {wl wh fl fh : Fin n → ℝ} (hw : wl ≤ wh) (hf : fl ≤ fh) :
    (fun p : (Fin n → ℝ) × (Fin n → ℝ) => p.1 ⬝ᵥ p.2) '' (Set.Icc wl wh ×ˢ Set.Icc fl fh) =
      Set.Icc (sumLow wl wh fl fh) (sumHigh wl wh fl fh) := by
  apply Set.Subset.antisymm
  · rintro _ ⟨p, ⟨h1, h2⟩, rfl⟩
    exact ⟨sumLow_le h1 h2, le_sumHigh h1 h2⟩
  · have hc : IsPreconnected ((fun p : (Fin n → ℝ) × (Fin n → ℝ) => p.1 ⬝ᵥ p.2) ''
        (Set.Icc wl wh ×ˢ Set.Icc fl fh)) :=
      ((convex_Icc wl wh).prod (convex_Icc fl fh)).isPreconnected.image _
        (continuous_fst.dotProduct continuous_snd).continuousOn
    obtain ⟨w1, hw1, f1, hf1, e1⟩ := exists_sumLow hw hf
    obtain ⟨w2, hw2, f2, hf2, e2⟩ := exists_sumHigh hw hf
    exact hc.Icc_subset ⟨(w1, f1), ⟨hw1, hf1⟩, e1⟩ ⟨(w2, f2), ⟨hw2, hf2⟩, e2⟩

/-! ### The composition with a remainder -/

/-- **The conditional composition.**  If the weights `w` and values `f` lie in the boxes, a real
`I` lies within `R` of `w ⬝ᵥ f`, and `R ≤ Rbar`, then every set that contains each real within
`Rbar` of each sum of the boxes contains `I`.  A quadrature rule supplies `w`, `f`, and `R`: the
true weights, the values at the true nodes, and an analytical bound on the rule's error. -/
theorem remainder_composition {n : ℕ} {wl wh fl fh w f : Fin n → ℝ} {I R Rbar : ℝ}
    {S : Set ℝ} (hS : ∀ w ∈ Set.Icc wl wh, ∀ f ∈ Set.Icc fl fh, ∀ J : ℝ, |J - w ⬝ᵥ f| ≤ Rbar → J ∈ S)
    (hw : w ∈ Set.Icc wl wh) (hf : f ∈ Set.Icc fl fh) (hI : |I - w ⬝ᵥ f| ≤ R) (hR : R ≤ Rbar) :
    I ∈ S :=
  hS w hw f hf I (hI.trans hR)

end Library.Numerics.LinearAlgebra.Interval.Contraction
