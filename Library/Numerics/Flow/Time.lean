module

public import Mathlib.Algebra.Order.Group.Pointwise.Interval
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Topology.Order.Compact
public import Mathlib.Topology.Order.IntermediateValue

@[expose] public section

/-!
A position estimate at a fixed physical time.  At a knot, the physical time `s` of a solution
may differ from the nominal time `t`.  The derivative of `(z − t) v(z) − x(z)` is
`(z − t) a(z)`.  Comparing its increment with a quadratic bounds the error of extrapolating
from `s` to `t` by the velocity at `s`, with right derivatives on the interval in increasing
time for either order of the endpoints.

For an acceleration estimate that depends on a lower bound on the radius, `radius_lower` uses
the same comparison on the projection of position onto the radial direction at the knot.
-/

namespace Library.Numerics.Flow

open Set

/-- A shift of either sign from `s` to `t`, using velocity `v₀` with error at most `dv` at
`s`.  The acceleration bound `A` applies on the interval between those times. -/
theorem time_shift {x v a : ℝ → ℝ} {s t v₀ dv A : ℝ}
    (hx : ContinuousOn x (uIcc s t))
    (hv : ContinuousOn v (uIcc s t))
    (hx' : ∀ z ∈ Ico (min s t) (max s t), HasDerivWithinAt x (v z) (Ici z) z)
    (hv' : ∀ z ∈ Ico (min s t) (max s t), HasDerivWithinAt v (a z) (Ici z) z)
    (ha : ∀ z ∈ Ico (min s t) (max s t), |a z| ≤ A)
    (hd : |v s - v₀| ≤ dv) :
    |x t - x s - v₀ * (t - s)| ≤ dv * |t - s| + A * (t - s) ^ 2 / 2 := by
  let D := fun z => (z - t) * v z - x z
  let sign : ℝ := if s ≤ t then -1 else 1
  have hs : ∀ z ∈ Ico (min s t) (max s t), sign * (z - t) = |z - t| := by
    intro z hz
    unfold sign
    split
    next h =>
      rw [max_eq_right h] at hz
      rw [abs_of_nonpos (sub_nonpos.mpr hz.2.le)]
      ring
    next h =>
      rw [min_eq_right (not_le.mp h).le] at hz
      rw [abs_of_nonneg (sub_nonneg.mpr hz.1), one_mul]
  have h := image_norm_le_of_norm_deriv_right_le_deriv_boundary
    (a := min s t) (b := max s t)
    (f := fun z => D z - D (min s t)) (f' := fun z => (z - t) * a z)
    (B := fun z => sign * A * ((z - t) ^ 2 - (min s t - t) ^ 2) / 2)
    (B' := fun z => sign * (z - t) * A)
    ((((continuousOn_id.sub continuousOn_const).mul hv).sub hx).sub continuousOn_const)
    (fun z hz => by
      have hid : HasDerivWithinAt (fun r => r - t) 1 (Ici z) z :=
        ((hasDerivAt_id' z).sub_const t).hasDerivWithinAt
      exact (((hid.fun_mul (hv' z hz)).fun_sub (hx' z hz)).sub_const (D (min s t))).congr_deriv
        (by ring))
    (by simp)
    (fun z => by
      have hq := (((hasDerivAt_id' z).sub_const t).pow 2).sub_const ((min s t - t) ^ 2)
      exact ((hq.const_mul (sign * A)).div_const 2).congr_deriv (by ring))
    (fun z hz => by
      rw [Real.norm_eq_abs, abs_mul, hs z hz]
      exact mul_le_mul_of_nonneg_left (ha z hz) (abs_nonneg _))
    (right_mem_Icc.mpr min_le_max)
  rw [Real.norm_eq_abs] at h
  have ht : |x t - x s - v s * (t - s)| ≤ A * (t - s) ^ 2 / 2 := by
    by_cases hst : s ≤ t
    · rw [min_eq_left hst, max_eq_right hst] at h
      rw [← abs_neg]
      convert h using 1
      · congr 1
        unfold D
        ring
      · simp only [sign, ite_eq_left hst]
        ring
    · have hts := (not_le.mp hst).le
      rw [min_eq_right hts, max_eq_left hts] at h
      convert h using 1
      · congr 1
        unfold D
        ring
      · simp only [sign, ite_eq_right hst]
        ring
  rw [show x t - x s - v₀ * (t - s) =
      (v s - v₀) * (t - s) + (x t - x s - v s * (t - s)) by ring]
  apply (abs_add_le _ _).trans
  rw [abs_mul]
  exact add_le_add (mul_le_mul_of_nonneg_right hd (abs_nonneg _)) ht

/-- A continuous radius cannot cross `floor` if the conditional lower bound up to
every possible first crossing is strictly larger. -/
private theorem above_floor {r : ℝ → ℝ} {s t floor lower : ℝ} (hr : ContinuousOn r (uIcc s t))
    (hs : floor ≤ r s) (hlt : floor < lower)
    (h : ∀ z ∈ uIcc s t, (∀ q ∈ uIcc s z, floor ≤ r q) → lower ≤ r z) :
    ∀ z ∈ uIcc s t, lower ≤ r z := by
  have safe : ∀ y ∈ uIcc s t, floor ≤ r y := by
    intro y hy
    by_contra! hbad
    let S := {z ∈ uIcc s t | r z ≤ floor}
    have hS : IsCompact S := isCompact_uIcc.of_isClosed_subset
      (isClosed_uIcc.isClosed_le hr continuousOn_const) (fun _ hz => hz.1)
    obtain ⟨z, ⟨hz, hlow⟩, hmin⟩ := hS.exists_isMinOn (f := fun z => |z - s|)
      ⟨y, hy, hbad.le⟩ (continuous_id.sub continuous_const).abs.continuousOn
    apply (hlt.trans_le (h z hz ?_)).not_ge hlow
    intro q hq
    by_contra! hq'
    have sub := uIcc_subset_uIcc_left (uIcc_subset_uIcc_left hz hq)
    obtain ⟨u, hu, he⟩ := intermediate_value_uIcc (hr.mono sub) (mem_uIcc_of_ge hq'.le hs)
    have hle : |q - s| ≤ |u - s| :=
      (abs_sub_left_of_mem_uIcc hq).trans (hmin (show u ∈ S from ⟨sub hu, he.le⟩))
    have huq : u = q := by
      rcases mem_uIcc.mp hu with hu | hu
      · rw [abs_of_nonneg (sub_nonneg.mpr (hu.1.trans hu.2)),
          abs_of_nonneg (sub_nonneg.mpr hu.1)] at hle
        exact le_antisymm hu.2 (by linarith)
      · rw [abs_of_nonpos (sub_nonpos.mpr (hu.1.trans hu.2)),
          abs_of_nonpos (sub_nonpos.mpr hu.2)] at hle
        exact le_antisymm (by linarith) hu.1
    exact hq'.ne (huq ▸ he)
  exact fun z hz => h z hz fun _ hq => safe _ (uIcc_subset_uIcc_left hz hq)

/-- Let `p` be the position projected onto the radial unit vector at `s`.  Thus `p s = r s`
and `p z ≤ r z` throughout the interval.  A bound on the projected acceleration where
`floor ≤ r` suffices if the largest possible radial loss leaves the radius above `floor`. -/
theorem radius_lower {p v a r : ℝ → ℝ} {s t V A floor : ℝ}
    (hr : ContinuousOn r (uIcc s t)) (hp : ContinuousOn p (uIcc s t))
    (hv : ContinuousOn v (uIcc s t)) (hs : p s = r s) (hpr : ∀ z ∈ uIcc s t, p z ≤ r z)
    (hp' : ∀ z ∈ Ico (min s t) (max s t), HasDerivWithinAt p (v z) (Ici z) z)
    (hv' : ∀ z ∈ Ico (min s t) (max s t), HasDerivWithinAt v (a z) (Ici z) z)
    (ha : ∀ z ∈ Ico (min s t) (max s t), floor ≤ r z → |a z| ≤ A)
    (hA : 0 ≤ A) (hV : |v s| ≤ V)
    (hgap : floor < r s - (V * |t - s| + A * (t - s) ^ 2 / 2)) :
    ∀ z ∈ uIcc s t, r s - (V * |t - s| + A * (t - s) ^ 2 / 2) ≤ r z := by
  have hV0 := (abs_nonneg _).trans hV
  refine above_floor hr (hgap.le.trans (sub_le_self _ (by positivity))) hgap ?_
  intro z hz hsafe
  have sub := uIcc_subset_uIcc_left hz
  have sub' : Ico (min s z) (max s z) ⊆ Ico (min s t) (max s t) :=
    Ico_subset_Ico (le_min (min_le_left _ _) hz.1) (max_le (le_max_left _ _) hz.2)
  have h := time_shift (s := s) (t := z) (v₀ := 0) (dv := V) (a := a) (hp.mono sub) (hv.mono sub)
    (fun q hq => hp' q (sub' hq)) (fun q hq => hv' q (sub' hq))
    (fun q hq => ha q (sub' hq) (hsafe q (Ico_subset_Icc_self hq)))
    (by simpa using hV)
  rw [hs, zero_mul, sub_zero] at h
  have hd := abs_sub_left_of_mem_uIcc hz
  have hle := h.trans (add_le_add (mul_le_mul_of_nonneg_left hd hV0)
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (sq_le_sq.mpr hd) hA)
      (by norm_num : (0 : ℝ) ≤ 2)))
  linarith [(abs_le.mp hle).1, hpr z hz]

end Library.Numerics.Flow
