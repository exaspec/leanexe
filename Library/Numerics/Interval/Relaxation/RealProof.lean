module

public import Library.Numerics.Interval.Relaxation.Spec
public import Mathlib.Analysis.Calculus.Deriv.MeanValue

@[expose] public section

/-!
The real facts of the relaxations.  `tanh' = 1 - tanh²` (`hasDerivAt_tanh'`), so the difference
`tanh z - α z` is nondecreasing on an interval where `α ≤ tanh'` (`gap_monotoneOn`) and
nonincreasing where `tanh' ≤ α` (`gap_antitoneOn`).  On such an interval the difference is least
and greatest at the ends, so a line below `tanh` at one end and above it at the other relaxes
`tanh` on the whole interval.  Elsewhere, by the mean value theorem, the difference equals its
value at the cell's left end plus `(tanh' ξ - α)(z - a)` (`gap_mean_value`).  A point of the
interval between the first and the last node of a nondecreasing partition lies in one of its cells
(`mem_cell`).
-/

namespace Library.Numerics.Interval.Relaxation

theorem hasDerivAt_tanh' (x : ℝ) : HasDerivAt Real.tanh (1 - Real.tanh x ^ 2) x := by
  have h := (Real.hasDerivAt_sinh x).div (Real.hasDerivAt_cosh x) (Real.cosh_pos x).ne'
  have e : Real.tanh = fun y => Real.sinh y / Real.cosh y := funext Real.tanh_eq_sinh_div_cosh
  rw [e]
  convert h using 1
  have hc := (Real.cosh_pos x).ne'
  have hs := Real.cosh_sq_sub_sinh_sq x
  field_simp

theorem hasDerivAt_gap (α x : ℝ) :
    HasDerivAt (fun z => Real.tanh z - α * z) (1 - Real.tanh x ^ 2 - α) x := by
  have h1 : HasDerivAt (fun z => α * z) α x := by simpa using (hasDerivAt_id x).const_mul α
  exact (hasDerivAt_tanh' x).fun_sub h1

theorem gap_continuous (α : ℝ) : Continuous fun z => Real.tanh z - α * z :=
  continuous_iff_continuousAt.2 fun x => (hasDerivAt_gap α x).continuousAt

/-- `tanh z - α z` is nondecreasing on `[a, b]` when `α ≤ tanh'` there. -/
theorem gap_monotoneOn {α a b : ℝ} (h : ∀ z, a ≤ z → z ≤ b → α ≤ 1 - Real.tanh z ^ 2) :
    MonotoneOn (fun z => Real.tanh z - α * z) (Set.Icc a b) := by
  refine monotoneOn_of_deriv_nonneg (convex_Icc a b) (gap_continuous α).continuousOn
    (fun x _ => (hasDerivAt_gap α x).differentiableAt.differentiableWithinAt) fun x hx => ?_
  rw [interior_Icc] at hx
  rw [(hasDerivAt_gap α x).deriv]
  linarith [h x hx.1.le hx.2.le]

/-- `tanh z - α z` is nonincreasing on `[a, b]` when `tanh' ≤ α` there. -/
theorem gap_antitoneOn {α a b : ℝ} (h : ∀ z, a ≤ z → z ≤ b → 1 - Real.tanh z ^ 2 ≤ α) :
    AntitoneOn (fun z => Real.tanh z - α * z) (Set.Icc a b) := by
  refine antitoneOn_of_deriv_nonpos (convex_Icc a b) (gap_continuous α).continuousOn
    (fun x _ => (hasDerivAt_gap α x).differentiableAt.differentiableWithinAt) fun x hx => ?_
  rw [interior_Icc] at hx
  rw [(hasDerivAt_gap α x).deriv]
  linarith [h x hx.1.le hx.2.le]

/-- **The parallel relaxation.**  If `α ≤ tanh'` on `[l, u]`, `βL ≤ tanh l - α l`, and
`tanh u - α u ≤ βU`, then `α z + βL ≤ tanh z ≤ α z + βU` on `[l, u]`. -/
theorem relaxes_parallel {l u α βL βU : ℝ}
    (h : ∀ z, l ≤ z → z ≤ u → α ≤ 1 - Real.tanh z ^ 2) (hL : βL ≤ Real.tanh l - α * l)
    (hU : Real.tanh u - α * u ≤ βU) : Relaxes l u α βL α βU := by
  intro z h1 h2
  have hm := gap_monotoneOn h
  have e1 := hm ⟨le_rfl, h1.trans h2⟩ ⟨h1, h2⟩ h1
  have e2 := hm ⟨h1, h2⟩ ⟨h1.trans h2, le_rfl⟩ h2
  simp only at e1 e2
  constructor <;> linarith

/-- **The mean value form.**  `tanh z - α z` is its value at `a` plus `(tanh' ξ - α)(z - a)` for
some `ξ` of `[a, z]`. -/
theorem gap_mean_value {α a z : ℝ} (h : a ≤ z) :
    ∃ ξ, a ≤ ξ ∧ ξ ≤ z ∧
      Real.tanh z - α * z = (Real.tanh a - α * a) + (1 - Real.tanh ξ ^ 2 - α) * (z - a) := by
  rcases eq_or_lt_of_le h with rfl | hlt
  · exact ⟨a, le_rfl, le_rfl, by ring⟩
  · obtain ⟨ξ, hξ, e⟩ := exists_hasDerivAt_eq_slope (fun z => Real.tanh z - α * z)
      (fun x => 1 - Real.tanh x ^ 2 - α) hlt (gap_continuous α).continuousOn
      (fun x _ => hasDerivAt_gap α x)
    refine ⟨ξ, hξ.1.le, hξ.2.le, ?_⟩
    rw [e]
    have hne : z - a ≠ 0 := sub_ne_zero.mpr hlt.ne'
    field_simp
    ring

/-- A point between the first node and node `k` of a nondecreasing sequence lies in a cell
`[xᵢ, xᵢ₊₁]` with `i < k`. -/
theorem mem_cell {x : ℕ → ℝ} {z : ℝ} :
    ∀ k, 1 ≤ k → x 0 ≤ z → z ≤ x k → ∃ i < k, x i ≤ z ∧ z ≤ x (i + 1)
  | 0, h, _, _ => absurd h (by norm_num)
  | k + 1, _, h0, hk => by
    by_cases hz : z ≤ x k
    · rcases Nat.eq_zero_or_pos k with rfl | hpos
      · exact ⟨0, by norm_num, h0, hk⟩
      · obtain ⟨i, hi, h1, h2⟩ := mem_cell k hpos h0 hz
        exact ⟨i, by omega, h1, h2⟩
    · exact ⟨k, by omega, (lt_of_not_ge hz).le, hk⟩

end Library.Numerics.Interval.Relaxation
