module

public import Library.Numerics.Burgers.Spec
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Tactic

@[expose] public section

/-!
The derivatives of the trigonometric series of the checker.  `serD K n ω c p q` is the derivative
of order `p` in `x` and `q` in `t` of `Σ_{k<K} Σ_{j<n} (c_{2k,j} cos(k ω x) + c_{2k+1,j}
sin(k ω x)) tʲ`, written with `cos(θ + p π/2)` and `sin(θ + p π/2)` and the descending factorial
`j (j - 1) ⋯ (j - q + 1)`, so that one more derivative in either variable raises `p` or `q` by one
(`hasDerivAt_serD_x`, `hasDerivAt_serD_t`).  `serD … 0 0` is `tpoly`, which therefore is `Smooth`
on every interval of times and has period `L`.
-/

namespace Library.Numerics.Burgers

open CodeLib.IEEE64 (value Finite)
open Set

/-- The value of word `i` of `c`. -/
noncomputable def cv (c : Array Float) (i : ℕ) : ℝ := value c[i]!.toBits

/-- `cos(θ + p π/2)`, the `p`-th derivative of `cos` at `θ`. -/
noncomputable def cosD (p : ℕ) (θ : ℝ) : ℝ := Real.cos (θ + p * (Real.pi / 2))

/-- `sin(θ + p π/2)`, the `p`-th derivative of `sin` at `θ`. -/
noncomputable def sinD (p : ℕ) (θ : ℝ) : ℝ := Real.sin (θ + p * (Real.pi / 2))

/-- `j (j - 1) ⋯ (j - q + 1) t^(j - q)`, the `q`-th derivative of `tʲ`. -/
noncomputable def tfac (q j : ℕ) (t : ℝ) : ℝ := (j.descFactorial q : ℝ) * t ^ (j - q)

/-- The derivative of order `p` in `x` and `q` in `t` of the series of `c`. -/
noncomputable def serD (K n : ℕ) (ω : ℝ) (c : Array Float) (p q : ℕ) (x t : ℝ) : ℝ :=
  ∑ k ∈ Finset.range K, ((k : ℝ) * ω) ^ p * ∑ j ∈ Finset.range n,
    (cv c (2 * k * n + j) * cosD p (k * ω * x) + cv c ((2 * k + 1) * n + j) * sinD p (k * ω * x)) *
      tfac q j t

theorem hasDerivAt_cosD (p : ℕ) (θ : ℝ) : HasDerivAt (cosD p) (cosD (p + 1) θ) θ := by
  have h := (Real.hasDerivAt_cos (θ + p * (Real.pi / 2))).comp θ ((hasDerivAt_id' θ).add_const _)
  unfold cosD
  refine (h.congr_deriv ?_)
  push_cast
  rw [show θ + ((p : ℝ) + 1) * (Real.pi / 2) = θ + p * (Real.pi / 2) + Real.pi / 2 by ring,
    Real.cos_add_pi_div_two]
  ring

theorem hasDerivAt_sinD (p : ℕ) (θ : ℝ) : HasDerivAt (sinD p) (sinD (p + 1) θ) θ := by
  have h := (Real.hasDerivAt_sin (θ + p * (Real.pi / 2))).comp θ ((hasDerivAt_id' θ).add_const _)
  unfold sinD
  refine (h.congr_deriv ?_)
  push_cast
  rw [show θ + ((p : ℝ) + 1) * (Real.pi / 2) = θ + p * (Real.pi / 2) + Real.pi / 2 by ring,
    Real.sin_add_pi_div_two]
  ring

theorem hasDerivAt_tfac (q j : ℕ) (t : ℝ) : HasDerivAt (tfac q j) (tfac (q + 1) j t) t := by
  unfold tfac
  by_cases hj : q < j
  · have h := (hasDerivAt_pow (j - q) t).const_mul (j.descFactorial q : ℝ)
    refine h.congr_deriv ?_
    rw [Nat.descFactorial_succ, show j - (q + 1) = j - q - 1 by omega]
    push_cast [Nat.cast_sub hj.le]
    ring
  · have h1 : j - q = 0 := by omega
    have h2 : j.descFactorial (q + 1) = 0 := Nat.descFactorial_eq_zero_iff_lt.mpr (by omega)
    rw [h1, h2]
    simpa using hasDerivAt_const t ((j.descFactorial q : ℝ))

theorem hasDerivAt_serD_x (K n : ℕ) (ω : ℝ) (c : Array Float) (p q : ℕ) (x t : ℝ) :
    HasDerivAt (fun y => serD K n ω c p q y t) (serD K n ω c (p + 1) q x t) x := by
  unfold serD
  refine HasDerivAt.fun_sum fun k _ => ?_
  have hk : ∀ j, HasDerivAt (fun y => (cv c (2 * k * n + j) * cosD p (k * ω * y) +
      cv c ((2 * k + 1) * n + j) * sinD p (k * ω * y)) * tfac q j t)
      ((cv c (2 * k * n + j) * (cosD (p + 1) (k * ω * x) * (k * ω)) +
        cv c ((2 * k + 1) * n + j) * (sinD (p + 1) (k * ω * x) * (k * ω))) * tfac q j t) x :=
    fun j => by
      have hc := (hasDerivAt_cosD p (k * ω * x)).comp x ((hasDerivAt_id' x).const_mul (k * ω))
      have hs := (hasDerivAt_sinD p (k * ω * x)).comp x ((hasDerivAt_id' x).const_mul (k * ω))
      have := ((hc.const_mul (cv c (2 * k * n + j))).add
        (hs.const_mul (cv c ((2 * k + 1) * n + j)))).mul_const (tfac q j t)
      simpa [Function.comp_def, mul_one] using this
  have := (HasDerivAt.fun_sum (u := Finset.range n) fun j _ => hk j).const_mul (((k : ℝ) * ω) ^ p)
  refine this.congr_deriv ?_
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

theorem hasDerivAt_serD_t (K n : ℕ) (ω : ℝ) (c : Array Float) (p q : ℕ) (x t : ℝ) :
    HasDerivAt (fun s => serD K n ω c p q x s) (serD K n ω c p (q + 1) x t) t := by
  unfold serD
  refine HasDerivAt.fun_sum fun k _ => ?_
  refine HasDerivAt.const_mul _ (HasDerivAt.fun_sum fun j _ => ?_)
  exact (hasDerivAt_tfac q j t).const_mul _

theorem continuous_serD (K n : ℕ) (ω : ℝ) (c : Array Float) (p q : ℕ) :
    Continuous fun z : ℝ × ℝ => serD K n ω c p q z.1 z.2 := by
  unfold serD cosD sinD tfac
  fun_prop

theorem serD_zero (K n : ℕ) (L : ℝ) (c : Array Float) (x t : ℝ) :
    serD K n (omega L) c 0 0 x t = tpoly K n L c x t := by
  unfold serD tpoly cosD sinD tfac cv
  refine Finset.sum_congr rfl fun k _ => ?_
  simp

theorem serD_periodic (K n : ℕ) {L : ℝ} (hL : L ≠ 0) (c : Array Float) (q : ℕ) (x t : ℝ) :
    serD K n (omega L) c 0 q (x + L) t = serD K n (omega L) c 0 q x t := by
  unfold serD cosD sinD
  refine Finset.sum_congr rfl fun k _ => ?_
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  have e : (k : ℝ) * omega L * (x + L) + ((0 : ℕ) : ℝ) * (Real.pi / 2) =
      (k : ℝ) * omega L * x + ((0 : ℕ) : ℝ) * (Real.pi / 2) + (k : ℕ) * (2 * Real.pi) := by
    unfold omega; field_simp; ring
  rw [e, Real.cos_add_nat_mul_two_pi, Real.sin_add_nat_mul_two_pi]

/-- The trigonometric polynomial is `Smooth` on every interval of times. -/
theorem smooth_tpoly (K n : ℕ) (L T : ℝ) (c : Array Float) :
    Smooth T (tpoly K n L c) (serD K n (omega L) c 0 1) (serD K n (omega L) c 1 0)
      (serD K n (omega L) c 2 0) := by
  have e : tpoly K n L c = serD K n (omega L) c 0 0 :=
    funext fun x => funext fun t => (serD_zero K n L c x t).symm
  rw [e]
  exact ⟨(continuous_serD K n _ c 0 0).continuousOn, (continuous_serD K n _ c 0 1).continuousOn,
    (continuous_serD K n _ c 1 0).continuousOn, (continuous_serD K n _ c 2 0).continuousOn,
    fun x t _ => hasDerivAt_serD_t K n _ c 0 0 x t, fun x t _ => hasDerivAt_serD_x K n _ c 0 0 x t,
    fun x t _ => hasDerivAt_serD_x K n _ c 1 0 x t⟩

theorem periodic_tpoly (K n : ℕ) {L : ℝ} (hL : L ≠ 0) (T : ℝ) (c : Array Float) :
    Periodic L T (tpoly K n L c) := fun x t _ => by
  rw [← serD_zero, ← serD_zero, serD_periodic K n hL c 0 x t]

end Library.Numerics.Burgers
