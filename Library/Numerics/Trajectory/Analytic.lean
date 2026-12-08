module

public import Library.Numerics.Trajectory.Spec
public import Library.Numerics.Interval.ArithEncloses
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

@[expose] public section

/-!
The analytic solutions of the test equations, and proofs that the premises of `SegmentClaim`
hold for them, so that a certified bound applies to a known function.  Exponential decay
`u' = -u` has `u0 e^(-t)`, the logistic equation `u' = u - u²` has `u0 / (u0 + (1 - u0) e^(-t))`
for `u0 > 0`, and the Riccati equation `u' = 1 + u²` has `tan (t + arctan u0)` while
`t + arctan u0 < π/2`.  The fields are the polynomials of the float arrays `#[0.0, -1.0]`,
`#[0.0, 1.0, -1.0]`, and `#[1.0, 0.0, 1.0]`.
-/

namespace Library.Numerics.Trajectory

open Set
open CodeLib.IEEE64 (value Finite)
open Library.Numerics.Polynomial (poly)
open Library.Numerics.Interval (zero_lit_value one_value neg_value)

theorem neg_one_value : value (-1.0 : Float).toBits = -1 := by
  rw [(neg_value one_value.1).2, one_value.2]

/-- The field of exponential decay. -/
def decayField : Array Float := #[0.0, -1.0]

/-- The logistic field `u - u²`. -/
def logisticField : Array Float := #[0.0, 1.0, -1.0]

/-- The Riccati field `1 + u²`. -/
def riccatiField : Array Float := #[1.0, 0.0, 1.0]

theorem poly_decayField : poly decayField = -Polynomial.X := by
  simp [poly, decayField, Finset.sum_range_succ, zero_lit_value.2, neg_one_value]

theorem poly_logisticField : poly logisticField = Polynomial.X - Polynomial.X ^ 2 := by
  simp [poly, logisticField, Finset.sum_range_succ, zero_lit_value.2, one_value.2, neg_one_value]
  ring

theorem poly_riccatiField : poly riccatiField = 1 + Polynomial.X ^ 2 := by
  simp [poly, riccatiField, Finset.sum_range_succ, zero_lit_value.2, one_value.2]

/-! ### Solutions -/

/-- A function with the derivative `F (u t)` at every `t` of `[0, T]` solves the equation. -/
theorem solves_of_hasDerivAt {F : Polynomial ℝ} {u : ℝ → ℝ} {T : ℝ}
    (h : ∀ t ∈ Icc 0 T, HasDerivAt u (F.eval (u t)) t) : Solves F u T :=
  fun t ht => (h t ht).hasDerivWithinAt

noncomputable def decay (u0 t : ℝ) : ℝ := u0 * Real.exp (-t)

theorem decay_solves (u0 T : ℝ) : Solves (poly decayField) (decay u0) T := by
  rw [poly_decayField]
  refine solves_of_hasDerivAt fun t _ => ?_
  have := ((hasDerivAt_neg t).exp).const_mul u0
  refine this.congr_deriv ?_
  simp only [decay, Polynomial.eval_neg, Polynomial.eval_X]
  ring

theorem decay_zero (u0 : ℝ) : decay u0 0 = u0 := by simp [decay]

noncomputable def logistic (u0 t : ℝ) : ℝ := u0 / (u0 + (1 - u0) * Real.exp (-t))

theorem logistic_den_pos {u0 t : ℝ} (hu0 : 0 < u0) (ht : 0 ≤ t) :
    0 < u0 + (1 - u0) * Real.exp (-t) := by
  have he := Real.exp_pos (-t)
  have he1 : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  rcases le_or_gt u0 1 with h1 | h1
  · nlinarith
  · nlinarith

theorem logistic_solves (u0 T : ℝ) (hu0 : 0 < u0) :
    Solves (poly logisticField) (logistic u0) T := by
  rw [poly_logisticField]
  refine solves_of_hasDerivAt fun t ht => ?_
  have hD := logistic_den_pos hu0 ht.1
  have hd : HasDerivAt (fun t => u0 + (1 - u0) * Real.exp (-t))
      ((1 - u0) * (Real.exp (-t) * -1)) t :=
    (((hasDerivAt_neg t).exp).const_mul (1 - u0)).const_add u0
  have := (hasDerivAt_const t u0).div hd hD.ne'
  refine this.congr_deriv ?_
  simp only [logistic, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_pow]
  field_simp
  ring

theorem logistic_zero (u0 : ℝ) : logistic u0 0 = u0 := by simp [logistic]

noncomputable def riccati (u0 t : ℝ) : ℝ := Real.tan (t + Real.arctan u0)

theorem riccati_solves (u0 T : ℝ) (hT : T + Real.arctan u0 < Real.pi / 2) :
    Solves (poly riccatiField) (riccati u0) T := by
  rw [poly_riccatiField]
  refine solves_of_hasDerivAt fun t ht => ?_
  have h1 : -(Real.pi / 2) < t + Real.arctan u0 := by
    linarith [ht.1, Real.neg_pi_div_two_lt_arctan u0]
  have h2 : t + Real.arctan u0 < Real.pi / 2 := by linarith [ht.2]
  have hc : Real.cos (t + Real.arctan u0) ≠ 0 :=
    (Real.cos_pos_of_mem_Ioo ⟨h1, h2⟩).ne'
  have hd : HasDerivAt (fun t => t + Real.arctan u0) 1 t := (hasDerivAt_id' t).add_const _
  have := (Real.hasDerivAt_tan hc).comp t hd
  refine this.congr_deriv ?_
  rw [Polynomial.eval_add, Polynomial.eval_one, Polynomial.eval_pow, Polynomial.eval_X]
  simp only [riccati, Real.tan_eq_sin_div_cos]
  field_simp
  linarith [Real.sin_sq_add_cos_sq (t + Real.arctan u0)]

theorem riccati_zero (u0 : ℝ) : riccati u0 0 = u0 := by simp [riccati, Real.tan_arctan]

/-! ### Certified bounds for the known solutions -/

/-- A bound that meets `SegmentClaim` for the logistic field bounds the distance of the logistic
solution from every `u0` of `[lo, hi]` with `u0 > 0` to the candidate on segment `k`. -/
theorem logistic_within {c : Array Float} {n : ℕ} {h lo hi rad : Float} {k : ℕ} {e : Float}
    (hc : SegmentClaim logisticField c n h lo hi rad k e) {u0 : ℝ} (hu0 : 0 < u0)
    (hin : u0 ∈ Icc (value lo.toBits) (value hi.toBits)) :
    ∀ s ∈ Icc 0 (value h.toBits),
      |logistic u0 (k * value h.toBits + s) - (piece c n k).eval s| ≤ value e.toBits :=
  hc.2.2.2.2 _ (logistic_solves u0 _ hu0) (by rw [logistic_zero]; exact hin)

theorem decay_within {c : Array Float} {n : ℕ} {h lo hi rad : Float} {k : ℕ} {e : Float}
    (hc : SegmentClaim decayField c n h lo hi rad k e) {u0 : ℝ}
    (hin : u0 ∈ Icc (value lo.toBits) (value hi.toBits)) :
    ∀ s ∈ Icc 0 (value h.toBits),
      |decay u0 (k * value h.toBits + s) - (piece c n k).eval s| ≤ value e.toBits :=
  hc.2.2.2.2 _ (decay_solves u0 _) (by rw [decay_zero]; exact hin)

theorem riccati_within {c : Array Float} {n : ℕ} {h lo hi rad : Float} {k : ℕ} {e : Float}
    (hc : SegmentClaim riccatiField c n h lo hi rad k e) {u0 : ℝ}
    (hT : (k + 1) * value h.toBits + Real.arctan u0 < Real.pi / 2)
    (hin : u0 ∈ Icc (value lo.toBits) (value hi.toBits)) :
    ∀ s ∈ Icc 0 (value h.toBits),
      |riccati u0 (k * value h.toBits + s) - (piece c n k).eval s| ≤ value e.toBits :=
  hc.2.2.2.2 _ (riccati_solves u0 _ hT) (by rw [riccati_zero]; exact hin)

end Library.Numerics.Trajectory
