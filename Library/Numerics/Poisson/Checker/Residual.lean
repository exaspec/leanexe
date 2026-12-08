module

public import Library.Numerics.Poisson.Checker.Spec
public import Library.Numerics.Polynomial.IntervalProof
public import Library.Numerics.Reductions.Binary64

@[expose] public section

/-!
The residual `-v'' - a` and its interval coefficients.  `residual a v` is the real polynomial
`-(poly v)'' - poly a`, whose coefficient of `tᵏ` is `rcoef a v k = -((k + 2)(k + 1) v_{k+2} + a_k)`
with coefficients past the end of an array taken as 0 (`residual_coeff`), so that it equals the sum
of its first `m` terms when `m ≥ a.size` and `m + 2 ≥ v.size` (`residual_eq_sum`).  The interval
`residualCoeff a v k` encloses `rcoef a v k` when `k + 2 ≤ 2^53`, since the conversions of `k + 2`
and `k + 1` are exact (`residualCoeff_encloses`).  Horner's rule with interval coefficients,
`hornerC`, keeps the partial sums `hseq` and `dseq` of the polynomial family enclosed at each step,
as `hornerDerivI` does with point coefficients, so a family of intervals that encloses the
residual's coefficients gives intervals of `r(t)` and `r'(t)` (`hornerC_residual`).
-/

namespace Library.Numerics.Poisson.Checker

open CodeLib.IEEE64 (value Finite)
open Library.Numerics.Interval Library.Numerics.Polynomial LeanExe.Dialect
open _root_.Polynomial

/-- The residual `-v'' - a` of the candidate `v` for the forcing `a`. -/
noncomputable def residual (a v : Array Float) : ℝ[X] :=
  -derivative (derivative (poly v)) - poly a

/-- The coefficient of `tᵏ` in the residual: `-((k + 2)(k + 1) v_{k+2} + a_k)`. -/
noncomputable def rcoef (a v : Array Float) (k : ℕ) : ℝ :=
  -(((k : ℝ) + 2) * ((k : ℝ) + 1) * cf v (k + 2) + cf a k)

theorem poly_coeff (a : Array Float) (k : ℕ) : (poly a).coeff k = cf a k := by
  unfold poly cf
  rw [finsetSum_coeff]
  simp only [coeff_C_mul_X_pow]
  rw [Finset.sum_ite_eq]
  simp

theorem residual_coeff (a v : Array Float) (k : ℕ) : (residual a v).coeff k = rcoef a v k := by
  unfold residual rcoef
  rw [coeff_sub, coeff_neg, coeff_derivative, coeff_derivative, poly_coeff, poly_coeff]
  push_cast
  ring

/-- The residual is the sum of its first `m` terms when `m` covers both arrays. -/
theorem residual_eq_sum (a v : Array Float) {m : ℕ} (ha : a.size ≤ m) (hv : v.size ≤ m + 2) :
    residual a v = ∑ k ∈ Finset.range m, C (rcoef a v k) * X ^ k := by
  ext k
  rw [residual_coeff, finsetSum_coeff]
  simp only [coeff_C_mul_X_pow]
  rw [Finset.sum_ite_eq]
  by_cases hk : k < m
  · simp [hk]
  · simp only [Finset.mem_range, hk, ite_false]
    unfold rcoef cf
    rw [ite_eq_right (by omega), ite_eq_right (by omega)]
    ring

theorem residual_eval (a v : Array Float) {m : ℕ} (ha : a.size ≤ m) (hv : v.size ≤ m + 2)
    (t : ℝ) : (residual a v).eval t = ∑ k ∈ Finset.range m, rcoef a v k * t ^ k := by
  rw [residual_eq_sum a v ha hv, eval_finsetSum]
  simp

theorem residual_derivative_eval (a v : Array Float) {m : ℕ} (ha : a.size ≤ m)
    (hv : v.size ≤ m + 2) (t : ℝ) :
    (residual a v).derivative.eval t =
      ∑ k ∈ Finset.range m, (k : ℝ) * rcoef a v k * t ^ (k - 1) := by
  rw [residual_eq_sum a v ha hv, derivative_sum, eval_finsetSum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [derivative_C_mul_X_pow]
  simp only [eval_mul, eval_C, eval_pow, eval_X]
  ring

/-! ### The interval coefficients -/

theorem toFloat_value {n : ℕ} (hn : n ≤ 2 ^ 53) :
    Finite (UInt64.ofNat n).toFloat.toBits ∧ value (UInt64.ofNat n).toFloat.toBits = n := by
  have hn' : (UInt64.ofNat n).toNat = n := UInt64.toNat_ofNat_of_lt' (by rw [UInt64.size]; omega)
  have h := Library.Numerics.Reductions.Binary64.toFloat_exact (UInt64.ofNat n) (by omega)
  rw [hn'] at h
  exact ⟨h.1, by have := h.2; rw [abs_nonpos_iff, sub_eq_zero] at this; exact this⟩

theorem cf_word {a : Array Float} {n : UInt64} {k : ℕ} (hs : a.size < 2 ^ 63) (hk : n.toNat = k) :
    Encloses (point (if n < a.size.toUInt64 then a[n.toNat]! else 0.0)) (cf a k) := by
  have hsz : a.size.toUInt64.toNat = a.size := size_toNat (by omega)
  unfold cf
  by_cases h : k < a.size
  · have hw : n < a.size.toUInt64 := by rw [UInt64.lt_iff_toNat_lt, hsz, hk]; exact h
    rw [ite_eq_left hw, ite_eq_left h, hk]
    exact encloses_point _
  · have hw : ¬n < a.size.toUInt64 := by rw [UInt64.lt_iff_toNat_lt, hsz, hk]; exact h
    rw [ite_eq_right hw, ite_eq_right h]
    exact point_zero_encloses

/-- The interval of `residualCoeff a v k` encloses the residual's coefficient of `tᵏ`. -/
theorem residualCoeff_encloses (a v : Array Float) (ha : a.size < 2 ^ 63) (hv : v.size < 2 ^ 63)
    {k : ℕ} (hk : k + 2 ≤ 2 ^ 53) :
    Encloses (residualCoeff a v (UInt64.ofNat k)) (rcoef a v k) := by
  have hk0 : (UInt64.ofNat k).toNat = k := UInt64.toNat_ofNat_of_lt' (by rw [UInt64.size]; omega)
  have h2 : UInt64.ofNat k + 2 = UInt64.ofNat (k + 2) := by
    apply UInt64.toNat_inj.mp
    rw [UInt64.toNat_add, hk0, UInt64.toNat_ofNat_of_lt' (by rw [UInt64.size]; omega)]
    simp only [UInt64.reduceToNat]
    omega
  have h1 : UInt64.ofNat k + 1 = UInt64.ofNat (k + 1) := by
    apply UInt64.toNat_inj.mp
    rw [UInt64.toNat_add, hk0, UInt64.toNat_ofNat_of_lt' (by rw [UInt64.size]; omega)]
    simp only [UInt64.reduceToNat]
    omega
  have e2 : (UInt64.ofNat (k + 2)).toNat = k + 2 :=
    UInt64.toNat_ofNat_of_lt' (by rw [UInt64.size]; omega)
  unfold residualCoeff
  dsimp only
  have f2 := toFloat_value (n := k + 2) hk
  have f1 := toFloat_value (n := k + 1) (by omega)
  have p2 : Encloses (point (UInt64.ofNat k + 2).toFloat) ((k : ℝ) + 2) := by
    rw [h2]; have := encloses_point (UInt64.ofNat (k + 2)).toFloat; rw [f2.2] at this
    push_cast at this; exact this
  have p1 : Encloses (point (UInt64.ofNat k + 1).toFloat) ((k : ℝ) + 1) := by
    rw [h1]; have := encloses_point (UInt64.ofNat (k + 1)).toFloat; rw [f1.2] at this
    push_cast at this; exact this
  have pw := cf_word (a := v) (n := UInt64.ofNat k + 2) (k := k + 2) hv (by rw [h2, e2])
  have pc := cf_word (a := a) (n := UInt64.ofNat k) (k := k) ha hk0
  exact encloses_neg (encloses_add (encloses_mul (encloses_mul p2 p1) pw) pc)

/-! ### Horner's rule with interval coefficients -/

/-- The state of `hornerC` after `k` steps over `c[0], …, c[n]`. -/
def cIstate (c : Array Interval) (X : Interval) (n : ℕ) : ℕ → Interval × Interval
  | 0 => (c[n]!, point 0.0)
  | k + 1 => (add (mul X (cIstate c X n k).1) c[n - 1 - k]!,
      add (mul X (cIstate c X n k).2) (cIstate c X n k).1)

theorem hornerC_eq (c : Array Interval) (X : Interval) (hX : X.status = 0) (h0 : 0 < c.size)
    (h : c.size < 2 ^ 64) : hornerC c X = cIstate c X (c.size - 1) (c.size - 1) := by
  have hne := size_ne_zero h h0
  have h1 := toNat_sub_one h h0
  have hX' : (X.status == 0) = true := beq_iff_eq.mpr hX
  simp only [hornerC, hX', hne, Bool.false_eq_true, ite_false, ite_true]
  rw [h1]
  have hl := loop_induction (n := c.size.toUInt64 - 1)
    (init := (c[c.size - 1]!, point (0.0 : Float)))
    (f := fun i s => (add (mul X s.1) c[(c.size.toUInt64 - 2 - i).toNat]!, add (mul X s.2) s.1))
    (fun k s => s = cIstate c X (c.size - 1) k) rfl (fun k s hk hs => by
      rw [h1] at hk
      subst hs
      simp only [cIstate]
      rw [toNat_sub_two h (by omega), show c.size - 2 - k = c.size - 1 - 1 - k by omega])
  rw [h1] at hl
  exact hl

theorem cIstate_encloses (c : Array Interval) (X : Interval) (n : ℕ) {t : ℝ} (ht : Encloses X t)
    {r : ℕ → ℝ} (hc : ∀ i ≤ n, Encloses c[i]! (r i)) (k : ℕ) (hk : k ≤ n) :
    Encloses (cIstate c X n k).1 (hseq r n t k) ∧ Encloses (cIstate c X n k).2 (dseq r n t k) := by
  induction k with
  | zero =>
    refine ⟨by rw [hseq_zero]; exact hc n le_rfl, ?_⟩
    rw [dseq_zero]
    exact point_zero_encloses
  | succ k ih =>
    obtain ⟨h1, h2⟩ := ih (by omega)
    rw [hseq_succ _ _ _ (by omega), dseq_succ _ _ _ (by omega)]
    exact ⟨encloses_add (encloses_mul ht h1) (hc _ (by omega)),
      encloses_add (encloses_mul ht h2) h1⟩

/-- **Horner's rule with interval coefficients.**  When `c[i]` encloses `r i` for every `i`, the
intervals of `hornerC c X` enclose `Σᵢ r i tⁱ` and its derivative `Σᵢ i r i tⁱ⁻¹` for every `t` that
`X` encloses. -/
theorem hornerC_encloses (c : Array Interval) (X : Interval) (hs : c.size < 2 ^ 64) {t : ℝ}
    (ht : Encloses X t) {r : ℕ → ℝ} (hc : ∀ i < c.size, Encloses c[i]! (r i)) :
    Encloses (hornerC c X).1 (∑ i ∈ Finset.range c.size, r i * t ^ i) ∧
      Encloses (hornerC c X).2 (∑ i ∈ Finset.range c.size, (i : ℝ) * r i * t ^ (i - 1)) := by
  by_cases hX : X.status = 0
  · rcases Nat.eq_zero_or_pos c.size with h0 | h0
    · have hX' : (X.status == 0) = true := beq_iff_eq.mpr hX
      simp only [hornerC, hX', ite_true, h0, Finset.range_zero, Finset.sum_empty]
      exact ⟨point_zero_encloses, point_zero_encloses⟩
    · rw [hornerC_eq c X hX h0 hs]
      have h := cIstate_encloses c X (c.size - 1) ht (fun i hi => hc i (by omega)) _ le_rfl
      rw [hseq_full, dseq_full, Nat.sub_add_cancel h0] at h
      exact h
  · have hX' : (X.status == 0) = false := by simpa using hX
    simp only [hornerC, hX', Bool.false_eq_true, ite_false]
    exact ⟨encloses_rejected _, encloses_rejected _⟩

/-- Intervals `R` of the residual's coefficients: `R` covers both arrays, and `R[i]` encloses the
coefficient of `tⁱ`. -/
def CoeffsEnclose (R : Array Interval) (a v : Array Float) : Prop :=
  a.size ≤ R.size ∧ v.size ≤ R.size + 2 ∧ ∀ i < R.size, Encloses R[i]! (rcoef a v i)

/-- With coefficient intervals of the residual, `hornerC` encloses `r(t)` and `r'(t)`. -/
theorem hornerC_residual {R : Array Interval} {a v : Array Float} (hR : CoeffsEnclose R a v)
    (hs : R.size < 2 ^ 64) (X : Interval) {t : ℝ} (ht : Encloses X t) :
    Encloses (hornerC R X).1 ((residual a v).eval t) ∧
      Encloses (hornerC R X).2 ((residual a v).derivative.eval t) := by
  obtain ⟨ha, hv, hc⟩ := hR
  rw [residual_eval a v ha hv, residual_derivative_eval a v ha hv]
  exact hornerC_encloses R X hs ht hc

end Library.Numerics.Poisson.Checker
