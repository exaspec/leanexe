module

public import Examples.PoissonRefine.Grid
public import Library.Numerics.Poisson.Learned.Spec

@[expose] public section

/-!
The application of `refined_bound` to a report of the learned operator's checker, and tests of its
premise that the fine grid refines the coarse one.

A report of status 0 or 2 that `LearnedSpec` describes on 128 cells holds a residual word above
the residual terms of arrays that enclose the forcing and the prediction's second derivative on the
cells.  The word `0x40442b6a557a413b` has the value `5677235234816315 / 2^47`, about `40.339`
(`residual_word_value`), so `|-v'' - a| ≤ 41` inside each cell for the prediction `v`
(`learned_residual`).
With a bound of `3113/1000000` on `|v - u|` at the nodes `i/1024`, `refined_bound` with `m = 128`
and `k = 8` gives `|v - u| ≤ 3113/1000000 + 41/(8 · 1024²)` on `[0, 1]`, below `3118/1000000`
(`learned_refined`, `learned_refined_lt`).  The theorems take the report through `LearnedSpec`
alone, so they hold for any report that the master theorem describes, and the nodal bound is a
premise about the exact prediction.

The tent `1 - |2x - 1|` with `a = 0` and `u = 0` meets every premise of the bound on two coarse
cells with residual 0 and the nodal bound `2/3` at the three fine cells' nodes `i/3`
(`tent_hypotheses`), while its error at `1/2` exceeds `2/3` (`tent_exceeds`), so the bound with
three fine cells over two coarse cells is false at the strength of these premises
(`alignment_needed`).  Every aligned grid of `2k` cells has `1/2` as a node and forces a nodal
bound of at least 1 (`tent_aligned_nodes`), and on the grid of four cells the tent meets the nodal
premise with `E = 1` and attains the bound 1 at `1/2` (`tent_aligned_attained`).
-/

namespace PoissonRefine

open Set
open CodeLib.IEEE64 (value)
open Library.Numerics.Poisson (Solves Regular)
open Library.Numerics.Poisson.Comparison (RegularOn Report)
open Library.Numerics.Poisson.Learned (LearnedSpec prediction forcing)

/-! ### The application to a report of `learnedPoisson` -/

set_option exponentiation.threshold 2048 in
/-- The exact value of the residual word `0x40442b6a557a413b`. -/
theorem residual_word_value : value 0x40442b6a557a413b = 5677235234816315 / 2 ^ 47 := by
  have h : Wasm.IEEE64.scaledValue 0x40442b6a557a413b = 5677235234816315 * 2 ^ 1027 := by
    decide +kernel
  rw [CodeLib.IEEE64.value, h]
  push_cast
  ring

/-- **The residual bound of a report.**  A report of status 0 or 2 on 128 cells whose residual word
has the bits `0x40442b6a557a413b` reports a value of at most 41, and the prediction is regular on
each closed cell `[j/128, (j+1)/128]` with `|-v'' - a| ≤ 41` inside it. -/
theorem learned_residual {P lo up : Array Float} {N : UInt64} {r : Report}
    (hs : LearnedSpec P lo up N r) (hsize : lo.size = 129) (hst : r.status = 0 ∨ r.status = 2)
    (hw : r.residual.toBits = 0x40442b6a557a413b) :
    value r.residual.toBits ≤ 41 ∧
      (∀ j : ℕ, j < 128 → RegularOn ((j : ℝ) / 128) (((j : ℝ) + 1) / 128) (prediction P)) ∧
      ∀ j : ℕ, j < 128 → ∀ x ∈ Ioo ((j : ℝ) / 128) (((j : ℝ) + 1) / 128),
        |-deriv (deriv (prediction P)) x - forcing x| ≤ 41 := by
  have hR : value r.residual.toBits ≤ 41 := by
    rw [hw, residual_word_value]
    norm_num
  obtain ⟨-, -, -, -, -, -, h02, -, -⟩ := hs
  obtain ⟨-, -, -, -, -, -, -, ⟨aLo, aHi, dLo, dHi, vLo, vHi, henc, -, -, hres⟩, -⟩ := h02 hst
  obtain ⟨haLo, -, -, -, -, -, he⟩ := henc
  rw [hsize] at haLo hres
  have hm : ((aLo.size : ℕ) : ℝ) = 128 := by
    rw [haLo]
    norm_num
  refine ⟨hR, fun j hj => ?_, fun j hj x hx => ?_⟩
  · have h := he.regular j (by omega)
    rwa [hm] at h
  · have hx' : x ∈ Ioo ((j : ℝ) / aLo.size) (((j : ℝ) + 1) / aLo.size) := by
      rwa [hm]
    obtain ⟨a1, a2⟩ := he.forcing j (by omega) x hx'
    obtain ⟨d1, d2⟩ := he.second j (by omega) x hx'
    obtain ⟨r1, r2⟩ := hres j (by omega)
    rw [abs_le]
    constructor <;> linarith

/-- **The refined bound.**  Under the premises of `learned_residual`, every solution `u` whose
distance from the prediction is at most `3113/1000000` at each node `i/1024`, `i = 0, …, 1024`,
lies within `3113/1000000 + 41/(8 · 1024²)` of the prediction on `[0, 1]`, and that bound is below
`3118/1000000`. -/
theorem learned_refined {P lo up : Array Float} {N : UInt64} {r : Report}
    (hs : LearnedSpec P lo up N r) (hsize : lo.size = 129) (hst : r.status = 0 ∨ r.status = 2)
    (hw : r.residual.toBits = 0x40442b6a557a413b) {u : ℝ → ℝ} (hu : Solves 1 forcing 0 0 u)
    (hn : ∀ i : ℕ, i ≤ 1024 →
      |prediction P ((i : ℝ) / 1024) - u ((i : ℝ) / 1024)| ≤ 3113 / 1000000) :
    (∀ x ∈ Icc (0 : ℝ) 1,
      |prediction P x - u x| ≤ 3113 / 1000000 + 41 / (8 * 1024 ^ 2)) ∧
      (3113 / 1000000 + 41 / (8 * 1024 ^ 2) : ℝ) < 3118 / 1000000 := by
  obtain ⟨-, hv, hr⟩ := learned_residual hs hsize hst hw
  have h128 : ((128 : ℕ) : ℝ) = 128 := by norm_num
  have h1024 : ((128 * 8 : ℕ) : ℝ) = 1024 := by norm_num
  have hb := refined_bound (m := 128) (k := 8) (E := 3113 / 1000000) (R := 41) (by norm_num)
    (by norm_num) hu (fun j hj => by rw [h128]; exact hv j hj)
    (fun j hj x hx => hr j hj x (by rwa [h128] at hx))
    (fun i hi => by rw [h1024]; exact hn i (by omega))
  refine ⟨fun x hx => ?_, by norm_num⟩
  have h := hb x hx
  rwa [h1024] at h

/-- **The strict bound.**  Under the same premises, the prediction lies strictly within
`3118/1000000` of the solution at every point of `[0, 1]`. -/
theorem learned_refined_lt {P lo up : Array Float} {N : UInt64} {r : Report}
    (hs : LearnedSpec P lo up N r) (hsize : lo.size = 129) (hst : r.status = 0 ∨ r.status = 2)
    (hw : r.residual.toBits = 0x40442b6a557a413b) {u : ℝ → ℝ} (hu : Solves 1 forcing 0 0 u)
    (hn : ∀ i : ℕ, i ≤ 1024 →
      |prediction P ((i : ℝ) / 1024) - u ((i : ℝ) / 1024)| ≤ 3113 / 1000000) :
    ∀ x ∈ Icc (0 : ℝ) 1, |prediction P x - u x| < 3118 / 1000000 := by
  obtain ⟨h, hlt⟩ := learned_refined hs hsize hst hw hu hn
  exact fun x hx => (h x hx).trans_lt hlt

/-! ### The tests of the premise that the fine grid refines the coarse one -/

/-- The tent `v(x) = 1 - |2x - 1|`. -/
noncomputable def tent (x : ℝ) : ℝ := 1 - |2 * x - 1|

theorem tent_left {x : ℝ} (hx : x ≤ 1 / 2) : tent x = 2 * x + 0 := by
  unfold tent
  rw [abs_of_nonpos (by linarith)]
  ring

theorem tent_right {x : ℝ} (hx : 1 / 2 ≤ x) : tent x = -2 * x + 2 := by
  unfold tent
  rw [abs_of_nonneg (by linarith)]
  ring

/-- A function affine with slope `s` on an open set has the derivative `s` there, and its
derivative has the derivative 0. -/
theorem affine_on_open {f : ℝ → ℝ} {U : Set ℝ} (hU : IsOpen U) {s c : ℝ}
    (hf : ∀ y ∈ U, f y = s * y + c) {x : ℝ} (hx : x ∈ U) :
    HasDerivAt f s x ∧ HasDerivAt (deriv f) 0 x := by
  have hd : ∀ y ∈ U, HasDerivAt f s y := by
    intro y hy
    have h : HasDerivAt (fun t => s * t + c) s y := by
      simpa using ((hasDerivAt_id y).const_mul s).add_const c
    exact h.congr_of_eventuallyEq (Filter.eventuallyEq_of_mem (hU.mem_nhds hy) hf)
  refine ⟨hd x hx, (hasDerivAt_const x s).congr_of_eventuallyEq ?_⟩
  exact Filter.eventuallyEq_of_mem (hU.mem_nhds hx) fun y hy => (hd y hy).deriv

/-- Away from `1/2` the tent has a derivative, and its derivative has the derivative 0. -/
theorem tent_away {x : ℝ} (hx : x ≠ 1 / 2) :
    DifferentiableAt ℝ tent x ∧ HasDerivAt (deriv tent) 0 x := by
  rcases hx.lt_or_gt with h | h
  · obtain ⟨h1, h2⟩ := affine_on_open isOpen_Iio (fun y hy => tent_left (le_of_lt hy)) h
    exact ⟨h1.differentiableAt, h2⟩
  · obtain ⟨h1, h2⟩ := affine_on_open isOpen_Ioi (fun y hy => tent_right (le_of_lt hy)) h
    exact ⟨h1.differentiableAt, h2⟩

theorem tent_cell_ne {j : ℕ} (hj : j < 2) {x : ℝ}
    (hx : x ∈ Ioo ((j : ℝ) / 2) (((j : ℝ) + 1) / 2)) : x ≠ 1 / 2 := by
  obtain ⟨h1, h2⟩ := hx
  interval_cases j
  · intro h
    rw [h] at h2
    norm_num at h2
  · intro h
    rw [h] at h1
    norm_num at h1

/-- **Test: the premises with three fine cells.**  With `a = 0` and `u = 0`, which solves the
problem, the tent is regular on both coarse cells with residual 0 inside them, and its distance
from `u` at the nodes `i/3` is at most `2/3`. -/
theorem tent_hypotheses :
    Solves 1 (fun _ => 0) 0 0 (fun _ => 0) ∧
      (∀ j : ℕ, j < 2 → RegularOn ((j : ℝ) / 2) (((j : ℝ) + 1) / 2) tent) ∧
      (∀ j : ℕ, j < 2 → ∀ x ∈ Ioo ((j : ℝ) / 2) (((j : ℝ) + 1) / 2),
        |-deriv (deriv tent) x - (fun _ => (0 : ℝ)) x| ≤ 0) ∧
      ∀ i : ℕ, i ≤ 3 → |tent ((i : ℝ) / 3) - (fun _ => (0 : ℝ)) ((i : ℝ) / 3)| ≤ 2 / 3 := by
  refine ⟨⟨Regular.of_hasDerivAt (f' := fun _ => 0) (f'' := fun _ => 0)
      (fun x => hasDerivAt_const x 0) (fun x => hasDerivAt_const x 0), fun x _ => by simp, rfl,
      rfl⟩, fun j hj => ⟨?_, ?_, ?_⟩, fun j hj x hx => ?_, fun i hi => ?_⟩
  · exact (continuous_const.sub ((continuous_const.mul continuous_id).sub
      continuous_const).abs).continuousOn
  · exact fun x hx => (tent_away (tent_cell_ne hj hx)).1.differentiableWithinAt
  · exact fun x hx => (tent_away (tent_cell_ne hj hx)).2.differentiableAt.differentiableWithinAt
  · rw [(tent_away (tent_cell_ne hj hx)).2.deriv]
    simp
  · interval_cases i <;> norm_num [tent]

/-- **Test: the conclusion fails.**  At `x = 1/2` the error exceeds `E + R/(8 · 3²) = 2/3`; it
equals 1, as `tent_aligned_attained` states. -/
theorem tent_exceeds :
    (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 ∧
      2 / 3 + 0 / (8 * (3 : ℝ) ^ 2) < |tent (1 / 2) - (fun _ => (0 : ℝ)) (1 / 2)| := by
  refine ⟨⟨by norm_num, by norm_num⟩, ?_⟩
  norm_num [tent]

/-- **Test: the bound fails on a grid that does not refine the coarse one.**  With `RegularOn` and
the residual bound on the two coarse cells and the nodal bound at the three fine cells' nodes `i/3`,
in place of `m k` cells, the bound is false: the tent refutes it. -/
theorem alignment_needed :
    ¬ ∀ (a u v : ℝ → ℝ) (E R : ℝ),
      Solves 1 a 0 0 u →
      (∀ j : ℕ, j < 2 → RegularOn ((j : ℝ) / 2) (((j : ℝ) + 1) / 2) v) →
      (∀ j : ℕ, j < 2 → ∀ x ∈ Ioo ((j : ℝ) / 2) (((j : ℝ) + 1) / 2),
        |-deriv (deriv v) x - a x| ≤ R) →
      (∀ i : ℕ, i ≤ 3 → |v ((i : ℝ) / 3) - u ((i : ℝ) / 3)| ≤ E) →
      ∀ x ∈ Icc (0 : ℝ) 1, |v x - u x| ≤ E + R / (8 * (3 : ℝ) ^ 2) := by
  intro h
  obtain ⟨hu, hv, hr, hn⟩ := tent_hypotheses
  obtain ⟨hx, hlt⟩ := tent_exceeds
  exact absurd (h _ _ tent (2 / 3) 0 hu hv hr hn (1 / 2) hx) (not_le.mpr hlt)

/-- **Test: every aligned grid sees the kink.**  On the grid of `2k` cells, the node `k` is `1/2`,
so a bound `E` on the tent's distance from `u = 0` at the nodes is at least 1. -/
theorem tent_aligned_nodes (k : ℕ) (hk : 0 < k) (E : ℝ)
    (hn : ∀ i : ℕ, i ≤ 2 * k → |tent ((i : ℝ) / ((2 * k : ℕ) : ℝ)) - 0| ≤ E) :
    1 ≤ E := by
  have h := hn k (by omega)
  have hk' : (k : ℝ) ≠ 0 := by exact_mod_cast hk.ne'
  have e : (k : ℝ) / ((2 * k : ℕ) : ℝ) = 1 / 2 := by
    push_cast
    field_simp
  rw [e] at h
  norm_num [tent] at h
  exact h

/-- **Test: the aligned premise and an attained bound.**  With `m = k = 2`, `E = 1`, and `R = 0`,
the tent meets the nodal premise of `refined_bound`, its other premises are those of
`tent_hypotheses`, and the bound `E + R / (8 (m k)²) = 1` equals the tent's error at `1/2`. -/
theorem tent_aligned_attained :
    (∀ i : ℕ, i ≤ 2 * 2 → |tent ((i : ℝ) / ((2 * 2 : ℕ) : ℝ)) - 0| ≤ 1) ∧
      |tent (1 / 2) - 0| = 1 + 0 / (8 * ((2 * 2 : ℕ) : ℝ) ^ 2) := by
  refine ⟨fun i hi => ?_, by norm_num [tent]⟩
  interval_cases i <;> norm_num [tent]

end PoissonRefine
