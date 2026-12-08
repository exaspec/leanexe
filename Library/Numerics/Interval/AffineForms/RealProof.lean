module

public import Library.Numerics.Interval.AffineForms.Spec

@[expose] public section

/-!
The real facts of the forms.  An affine combination `Σₖ wₖ Fₖ + b` of represented functions is
represented by any center and coefficients near the exact ones, `Σₖ wₖ cₖ + b` and `Σₖ wₖ gₖᵢ`,
when the residual radius covers the propagated residuals `Σₖ |wₖ| rₖ`, the center's distance, and
each coefficient's distance times the variable's half-width (`represents_affine`).  A represented
function lies within the radius `Σᵢ |gᵢ| hᵢ + r` of the center on the box (`represents_range`).
The coordinate `t ↦ c + tₖ` of the box of a network's input is represented exactly by the form with
center `c`, coefficient 1 at `k` and 0 elsewhere, and residual 0 (`represents_coordinate`); a point
`x` with `|xₖ - cₖ| ≤ hₖ` is `c + t` for the point `t = x - c` of the box.
-/

namespace Library.Numerics.Interval.AffineForms

/-- **The affine step of the forms.** -/
theorem represents_affine {n p : ℕ} {h : Fin p → ℝ} {w : Fin n → ℝ} {b : ℝ} {c : Fin n → ℝ}
    {g : Fin n → Fin p → ℝ} {r : Fin n → ℝ} {F : Fin n → (Fin p → ℝ) → ℝ}
    (hF : ∀ k, Represents h (c k) (g k) (r k) (F k)) {c' r' ec : ℝ} {g' eg : Fin p → ℝ}
    (hc : |c' - (∑ k, w k * c k + b)| ≤ ec) (hg : ∀ i, |g' i - ∑ k, w k * g k i| ≤ eg i)
    (hr : ∑ k, |w k| * r k + ec + ∑ i, eg i * h i ≤ r') :
    Represents h c' g' r' fun t => ∑ k, w k * F k t + b := by
  intro t ht
  set e : Fin n → ℝ := fun k => F k t - (c k + ∑ i, g k i * t i)
  have he : ∀ k, |e k| ≤ r k := fun k => hF k t ht
  have hsplit : ∑ k, w k * F k t + b - (c' + ∑ i, g' i * t i) =
      ∑ k, w k * e k + ((∑ k, w k * c k + b) - c') +
        ∑ i, ((∑ k, w k * g k i) - g' i) * t i := by
    have hF' : ∀ k, F k t = e k + c k + ∑ i, g k i * t i := fun k => by simp only [e]; ring
    have hswap : ∑ k, w k * ∑ i, g k i * t i = ∑ i, (∑ k, w k * g k i) * t i := by
      simp only [Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => by ring
    simp only [hF', mul_add, Finset.sum_add_distrib, hswap, sub_mul, Finset.sum_sub_distrib]
    ring
  rw [hsplit]
  have h1 : |∑ k, w k * e k| ≤ ∑ k, |w k| * r k :=
    (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left (he k) (abs_nonneg _))
  have h2 : |(∑ k, w k * c k + b) - c'| ≤ ec := by rw [abs_sub_comm]; exact hc
  have h3 : |∑ i, ((∑ k, w k * g k i) - g' i) * t i| ≤ ∑ i, eg i * h i :=
    (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => by
      rw [abs_mul, abs_sub_comm]
      exact mul_le_mul (hg i) (ht i) (abs_nonneg _) ((abs_nonneg _).trans (hg i)))
  calc _ ≤ |∑ k, w k * e k + ((∑ k, w k * c k + b) - c')| +
        |∑ i, ((∑ k, w k * g k i) - g' i) * t i| := abs_add_le _ _
    _ ≤ |∑ k, w k * e k| + |(∑ k, w k * c k + b) - c'| +
        |∑ i, ((∑ k, w k * g k i) - g' i) * t i| := by gcongr; exact abs_add_le _ _
    _ ≤ _ := by linarith

/-- **The range of a form.**  A represented function lies within `Σᵢ |gᵢ| hᵢ + r` of the center at
every point of the box. -/
theorem represents_range {p : ℕ} {h : Fin p → ℝ} {c r : ℝ} {g : Fin p → ℝ}
    {f : (Fin p → ℝ) → ℝ} (hf : Represents h c g r f) {t : Fin p → ℝ} (ht : ∀ i, |t i| ≤ h i) :
    c - (∑ i, |g i| * h i + r) ≤ f t ∧ f t ≤ c + (∑ i, |g i| * h i + r) := by
  have e := hf t ht
  have hs : |∑ i, g i * t i| ≤ ∑ i, |g i| * h i :=
    (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left (ht i) (abs_nonneg _))
  rw [abs_le] at e hs
  constructor <;> linarith [e.1, e.2, hs.1, hs.2]

/-- **The forms of the input.**  The coordinate `t ↦ c + tₖ` is represented by the form with
center `c`, coefficient 1 for variable `k` and 0 for the others, and residual radius 0. -/
theorem represents_coordinate {p : ℕ} (h : Fin p → ℝ) (c : ℝ) (k : Fin p) :
    Represents h c (fun i => if i = k then 1 else 0) 0 fun t => c + t k := by
  intro t _
  simp [ite_mul]

end Library.Numerics.Interval.AffineForms
