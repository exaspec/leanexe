module

public import Library.Numerics.Burgers.Energy
public import Library.Numerics.Burgers.TimeShift

@[expose] public section

/-! Transfer an error bound on a unit spatial period between two rounded fields
at a join, or from the local polynomial back to the original at any time in a slab.
No smoothness across a join is required. -/

namespace Library.Numerics.Burgers.TimeShift

open Set MeasureTheory intervalIntegral

noncomputable def error (f u : ℝ → ℝ) : ℝ :=
  Real.sqrt (∫ x in (0 : ℝ)..1, (f x - u x) ^ 2)

/-- A pointwise allowance of B costs at most B in spatial L² on a unit period. -/
theorem transfer {f g u : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) (hu : Continuous u)
    {B : ℝ} (hb : ∀ x, |g x - f x| ≤ B) : error g u ≤ error f u + B := by
  have hB := (abs_nonneg _).trans (hb 0)
  let e := fun x => f x - u x
  have he : Continuous e := hf.sub hu
  let A := ∫ x in (0 : ℝ)..1, |e x|
  let E := ∫ x in (0 : ℝ)..1, e x ^ 2
  have ii : ∀ {p : ℝ → ℝ}, Continuous p → IntervalIntegrable p volume 0 1 :=
    fun hp => hp.intervalIntegrable _ _
  have hA : A ^ 2 ≤ E := by
    have h : ∫ x in (0 : ℝ)..1, 2 * A * |e x| ≤ ∫ x in (0 : ℝ)..1, e x ^ 2 + A ^ 2 := by
      refine intervalIntegral.integral_mono_on zero_le_one (ii (by fun_prop)) (ii (by fun_prop)) fun x _ => ?_
      nlinarith [sq_nonneg (|e x| - A), sq_abs (e x)]
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add (ii (by fun_prop)) (ii (by fun_prop)),
      intervalIntegral.integral_const, smul_eq_mul] at h
    change 2 * A * A ≤ E + (1 - 0) * A ^ 2 at h
    nlinarith
  have hE : 0 ≤ E := (sq_nonneg A).trans hA
  have h : ∫ x in (0 : ℝ)..1, (g x - u x) ^ 2 ≤
      ∫ x in (0 : ℝ)..1, (e x ^ 2 + 2 * B * |e x| + B ^ 2) := by
    refine intervalIntegral.integral_mono_on zero_le_one (ii (by fun_prop)) (ii (by fun_prop)) fun x _ => ?_
    have hx : |g x - u x| ≤ B + |e x| :=
      (abs_sub_le (g x) (f x) (u x)).trans (add_le_add_left (hb x) _)
    nlinarith [pow_le_pow_left₀ (abs_nonneg _) hx 2, sq_abs (e x), sq_abs (g x - u x)]
  rw [intervalIntegral.integral_add (ii (by fun_prop)) (ii (by fun_prop)),
    intervalIntegral.integral_add (ii (by fun_prop)) (ii (by fun_prop)), intervalIntegral.integral_const_mul, intervalIntegral.integral_const,
    smul_eq_mul] at h
  change (∫ x in (0 : ℝ)..1, (g x - u x) ^ 2) ≤ E + 2 * B * A + (1 - 0) * B ^ 2 at h
  have ha : A ≤ Real.sqrt E := (le_abs_self A).trans (by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt hA)
  change Real.sqrt _ ≤ Real.sqrt E + B
  refine Real.sqrt_le_iff.mpr ⟨add_nonneg (Real.sqrt_nonneg _) hB, h.trans ?_⟩
  nlinarith [Real.sq_sqrt hE, mul_le_mul_of_nonneg_left ha hB]

noncomputable def profile (m n : ℕ) (basis : ℕ → ℝ → ℝ) (c : ℕ → ℕ → ℝ) (t x : ℝ) : ℝ :=
  field m n (fun k => basis k x) c t

/-- The jump enters before the growth factor, while displacement is charged
afterwards. The local stability premise can be used at every s in the slab. -/
theorem corrected_step {m n : ℕ} (hn : 0 < n) {basis : ℕ → ℝ → ℝ}
    (hc : ∀ k, Continuous (basis k)) (hb : ∀ x, ∀ k ∈ Finset.range m, |basis k x| ≤ 1)
    (previous original rounded : ℕ → ℕ → ℝ) (a : ℝ) {s dt : ℝ} (hs : 0 ≤ s) (hd : s ≤ dt)
    {start finish : ℝ → ℝ} (ha : Continuous start) (hz : Continuous finish)
    {factor source : ℝ} (hf : 0 ≤ factor)
    (localBound : error (profile m n basis rounded s) finish ≤
      factor * (error (profile m n basis rounded 0) start + source)) :
    error (profile m n basis original (a + s)) finish ≤
      factor * (error (profile m n basis previous dt) start +
        (∑ k ∈ Finset.range m, |eval n (previous k) dt - rounded k 0|) + source) +
        ∑ k ∈ Finset.range m, displacement n (original k) (rounded k) a dt := by
  have cont : ∀ c t, Continuous (profile m n basis c t) := by
    intro c t
    unfold profile field
    exact continuous_finsetSum _ fun k _ => continuous_const.mul (hc k)
  have join := transfer (cont previous dt) (cont rounded 0) ha
    (fun x => (abs_sub_comm _ _).le.trans
      (join_bound (c := previous) (r := rounded) (hb x) hn dt))
  have disp := transfer (cont rounded s) (cont original (a + s)) hz
    (fun x => slab_bound (c := original) (r := rounded) (hb x) a hs hd)
  exact disp.trans (add_le_add_left (localBound.trans
    (mul_le_mul_of_nonneg_left (add_le_add_left join _) hf)) _)

#print axioms corrected_step
#print axioms transfer

end Library.Numerics.Burgers.TimeShift
