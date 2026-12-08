module

public import Library.Numerics.Interval.Crown.Spec

@[expose] public section

/-!
The real steps of the backward substitution, for vectors as functions on `ℕ` of which the first
`n` values count.  Through an affine map, `pᵀ (W z + b) = (Wᵀ p)ᵀ z + pᵀ b` (`affine_swap`).
Through `tanh` with a relaxation `aLᵢ y + bLᵢ ≤ tanh y ≤ aUᵢ y + bUᵢ` of each neuron, a coefficient
of at least 0 takes the upper line and a negative one the lower line, so that
`pᵀ tanh y ≤ Σ pᵢ aᵢ yᵢ + Σ pᵢ bᵢ` (`relax_sum`; Hsiang, George, and Anandkumar,
arXiv:2611.09038v1, Appendix D.3).  For floats `p'` within `eⱼ` of exact coefficients `q`,
`qᵀ z ≤ p'ᵀ z + Σ eⱼ Mⱼ` when `|zⱼ| ≤ Mⱼ` (`charge_sum`).
-/

namespace Library.Numerics.Interval.Crown

open Finset

theorem affine_swap (m n : ℕ) (p b z : ℕ → ℝ) (w : ℕ → ℕ → ℝ) :
    ∑ i ∈ range m, p i * (∑ j ∈ range n, w i j * z j + b i) =
      ∑ j ∈ range n, (∑ i ∈ range m, w i j * p i) * z j + ∑ i ∈ range m, p i * b i := by
  simp only [mul_add, sum_add_distrib, mul_sum, sum_mul]
  congr 1
  rw [sum_comm]
  refine sum_congr rfl fun j _ => sum_congr rfl fun i _ => ?_
  ring

/-- The sign split of the relaxations: a coefficient of at least 0 takes the upper line, a negative
one the lower line. -/
theorem relax_sum (m : ℕ) (p y l u aL bL aU bU : ℕ → ℝ)
    (hR : ∀ i < m, ∀ z, l i ≤ z → z ≤ u i →
      aL i * z + bL i ≤ Real.tanh z ∧ Real.tanh z ≤ aU i * z + bU i)
    (hy : ∀ i < m, l i ≤ y i ∧ y i ≤ u i) :
    ∑ i ∈ range m, p i * Real.tanh (y i) ≤
      ∑ i ∈ range m, p i * (if 0 ≤ p i then aU i else aL i) * y i +
        ∑ i ∈ range m, p i * (if 0 ≤ p i then bU i else bL i) := by
  rw [← sum_add_distrib]
  refine sum_le_sum fun i hi => ?_
  have hi' := mem_range.mp hi
  obtain ⟨h1, h2⟩ := hR i hi' (y i) (hy i hi').1 (hy i hi').2
  by_cases hp : 0 ≤ p i
  · rw [ite_eq_left hp, ite_eq_left hp]
    nlinarith
  · rw [ite_eq_right hp, ite_eq_right hp]
    nlinarith

/-- Exact coefficients `q` within `eⱼ` of floats `p'`, on values `|zⱼ| ≤ Mⱼ`. -/
theorem charge_sum (n : ℕ) (q p' e M z : ℕ → ℝ) (hq : ∀ j < n, |q j - p' j| ≤ e j)
    (hz : ∀ j < n, |z j| ≤ M j) :
    ∑ j ∈ range n, q j * z j ≤ ∑ j ∈ range n, p' j * z j + ∑ j ∈ range n, e j * M j := by
  rw [← sum_add_distrib]
  refine sum_le_sum fun j hj => ?_
  have hj' := mem_range.mp hj
  have h1 := hq j hj'
  have h2 := hz j hj'
  have e1 : q j * z j - p' j * z j ≤ |q j - p' j| * |z j| := by
    rw [← abs_mul, ← sub_mul]; exact le_abs_self _
  have e2 : |q j - p' j| * |z j| ≤ e j * M j :=
    mul_le_mul h1 h2 (abs_nonneg _) ((abs_nonneg _).trans h1)
  linarith

end Library.Numerics.Interval.Crown
