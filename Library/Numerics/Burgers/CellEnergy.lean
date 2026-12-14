module

public import Library.Numerics.Burgers.Energy

@[expose] public section

/-!
The real estimate behind the unit-period spatial experiment. The residual can
vary in space. For each time we integrate the squared bound over each cell
separately before taking the square root. The slope bound stays uniform.
-/

namespace Library.Numerics.Burgers.CellEnergy

open Set MeasureTheory

noncomputable def rms (n : ℕ) (B : ℕ → ℝ) : ℝ :=
  Real.sqrt ((∑ i ∈ Finset.range n, B i ^ 2) / n)

theorem integral_sq_le {n : ℕ} (hn : 0 < n) {g : ℝ → ℝ} (hg : Continuous g) (B : ℕ → ℝ)
    (h : ∀ i < n, ∀ x ∈ Icc ((i : ℝ) / n) (((i : ℝ) + 1) / n), |g x| ≤ B i) :
    ∫ x in (0 : ℝ)..1, g x ^ 2 ≤ rms n B ^ 2 := by
  let a : ℕ → ℝ := fun i => i / (n : ℝ)
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have h2 : Continuous fun x => g x ^ 2 := hg.pow 2
  have split := intervalIntegral.sum_integral_adjacent_intervals
    (f := fun x => g x ^ 2) (μ := volume) (n := n) (a := a)
    (fun i _ => h2.intervalIntegrable (a i) (a (i + 1)))
  have h0 : a 0 = 0 := by simp [a]
  have h1 : a n = 1 := div_self hn'.ne'
  rw [h0, h1] at split
  rw [← split, rms, Real.sq_sqrt (by positivity), Finset.sum_div]
  refine Finset.sum_le_sum fun i hi => ?_
  have hai : a (i + 1) = ((i : ℝ) + 1) / n := by simp [a]
  have hab : a i ≤ a (i + 1) := by
    rw [hai]
    exact div_le_div_of_nonneg_right (by linarith) hn'.le
  have hb : ∀ x ∈ Icc (a i) (a (i + 1)), g x ^ 2 ≤ B i ^ 2 := by
    rw [hai]
    intro x hx
    have hx' := h i (Finset.mem_range.mp hi) x hx
    exact (sq_abs _).symm.le.trans (pow_le_pow_left₀ (abs_nonneg _) hx' 2)
  refine (intervalIntegral.integral_mono_on hab (h2.intervalIntegrable _ _)
    (intervalIntegrable_const (μ := volume) (c := B i ^ 2)) hb).trans ?_
  rw [intervalIntegral.integral_const, smul_eq_mul, hai]
  dsimp [a]
  exact le_of_eq (by ring)

theorem weighted_slab {ν T : ℝ} (hν : 0 ≤ ν) {f : ℝ → ℝ → ℝ} {u0 : ℝ → ℝ}
    {u v vt vx vxx : ℝ → ℝ → ℝ} (hu : IsBurgersSolution ν 1 T f u0 u)
    (hv : Smooth T v vt vx vxx) (hp : Periodic 1 T v)
    {a b γ : ℝ} (ha : 0 ≤ a) (hb : b ≤ T) (hγ : 0 ≤ γ)
    (hs : ∀ x ∈ Icc 0 1, ∀ t ∈ Ioo a b, -vx x t ≤ 2 * γ)
    {n : ℕ} (hn : 0 < n) (B : ℕ → ℝ)
    (hc : ∀ t ∈ Ioo a b, Continuous fun x => vt x t + v x t * vx x t - ν * vxx x t - f x t)
    (hr : ∀ t ∈ Ioo a b, ∀ i < n, ∀ x ∈ Icc ((i : ℝ) / n) (((i : ℝ) + 1) / n),
      |vt x t + v x t * vx x t - ν * vxx x t - f x t| ≤ B i) :
    ∀ t ∈ Icc a b, Real.sqrt (∫ x in (0 : ℝ)..1, (v x t - u x t) ^ 2) ≤
      Real.exp (γ * (t - a)) * (Real.sqrt (∫ x in (0 : ℝ)..1, (v x a - u x a) ^ 2) +
        rms n B * (t - a)) :=
  burgers_slab hν hu hv hp ha hb hγ (Real.sqrt_nonneg _) hs
    (fun t ht => integral_sq_le hn (hc t ht) B (hr t ht)) zero_le_one

#print axioms integral_sq_le
#print axioms weighted_slab

end Library.Numerics.Burgers.CellEnergy
