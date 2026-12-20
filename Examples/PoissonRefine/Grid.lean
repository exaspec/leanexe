module

public import Library.Numerics.Poisson.Comparison.Real

@[expose] public section

/-!
The error bound of a candidate for `-u'' = a` on `(0, 1)` with zero boundary values from a
residual bound on the `m` cells `[j/m, (j+1)/m]` and a nodal bound on the finer grid of `m k`
cells.  The fine cell `l` lies in the coarse cell `l / k`, since `(l / k) k ≤ l < (l / k + 1) k`
(`fine_cell_le`), so the candidate's regularity and residual bound pass from the coarse cell to the
fine one (`regularOn_mono`), and the comparison checker's `grid_bound` applies on the fine grid.
The candidate needs regularity on each closed coarse cell only, with no regularity across the
coarse nodes, which are nodes of the fine grid.
-/

namespace PoissonRefine

open Set
open Library.Numerics.Poisson (Solves)
open Library.Numerics.Poisson.Comparison (RegularOn grid_bound)

/-- A function regular on `[p, q]` is regular on every `[p', q']` inside it. -/
theorem regularOn_mono {p q p' q' : ℝ} {v : ℝ → ℝ} (h : RegularOn p q v) (hp : p ≤ p')
    (hq : q' ≤ q) : RegularOn p' q' v :=
  ⟨h.continuousOn.mono (Icc_subset_Icc hp hq), h.differentiableOn.mono (Ioo_subset_Ioo hp hq),
    h.differentiableOn_deriv.mono (Ioo_subset_Ioo hp hq)⟩

/-- The ends of the fine cell `l` of the grid of `m k` cells lie in the coarse cell `l / k` of the
grid of `m` cells. -/
theorem fine_cell_le {m k : ℕ} (hm : 0 < m) (hk : 0 < k) (l : ℕ) :
    ((l / k : ℕ) : ℝ) / m ≤ (l : ℝ) / ((m * k : ℕ) : ℝ) ∧
      ((l : ℝ) + 1) / ((m * k : ℕ) : ℝ) ≤ (((l / k : ℕ) : ℝ) + 1) / m := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have e : (k : ℝ) * ((l / k : ℕ) : ℝ) + ((l % k : ℕ) : ℝ) = l := by
    exact_mod_cast Nat.div_add_mod l k
  have r0 : (0 : ℝ) ≤ ((l % k : ℕ) : ℝ) := Nat.cast_nonneg _
  have r1 : ((l % k : ℕ) : ℝ) + 1 ≤ k := by exact_mod_cast Nat.mod_lt l hk
  have hmk : ((m * k : ℕ) : ℝ) = (m : ℝ) * k := by push_cast; ring
  rw [hmk]
  constructor
  · rw [div_le_div_iff₀ hm' (by positivity), ← e]
    nlinarith [mul_nonneg r0 hm'.le]
  · rw [div_le_div_iff₀ (by positivity) hm', ← e]
    nlinarith [mul_le_mul_of_nonneg_right r1 hm'.le]

/-- **The bound on an aligned finer grid.**  Let `u` solve `-u'' = a` on `(0, 1)` with zero
boundary values, and let `v` be regular on each of the `m` closed cells `[j/m, (j+1)/m]`, with
`|-v'' - a| ≤ R` inside each of them.  If `|v - u| ≤ E` at each of the `m k + 1` nodes `i/(m k)`,
then `|v x - u x| ≤ E + R / (8 (m k)²)` at every `x` of `[0, 1]`. -/
theorem refined_bound {m k : ℕ} (hm : 0 < m) (hk : 0 < k) {a u v : ℝ → ℝ} {E R : ℝ}
    (hu : Solves 1 a 0 0 u)
    (hv : ∀ j < m, RegularOn ((j : ℝ) / m) (((j : ℝ) + 1) / m) v)
    (hr : ∀ j < m, ∀ x ∈ Ioo ((j : ℝ) / m) (((j : ℝ) + 1) / m),
      |-deriv (deriv v) x - a x| ≤ R)
    (hn : ∀ i ≤ m * k,
      |v ((i : ℝ) / ((m * k : ℕ) : ℝ)) - u ((i : ℝ) / ((m * k : ℕ) : ℝ))| ≤ E) :
    ∀ x ∈ Icc (0 : ℝ) 1, |v x - u x| ≤ E + R / (8 * ((m * k : ℕ) : ℝ) ^ 2) := by
  have hj : ∀ l < m * k, l / k < m := fun l hl => (Nat.div_lt_iff_lt_mul hk).2 hl
  refine grid_bound (Nat.mul_pos hm hk) hu (fun l hl => ?_) (fun l hl x hx => ?_) hn
  · obtain ⟨h1, h2⟩ := fine_cell_le hm hk l
    exact regularOn_mono (hv (l / k) (hj l hl)) h1 h2
  · obtain ⟨h1, h2⟩ := fine_cell_le hm hk l
    exact hr (l / k) (hj l hl) x ⟨h1.trans_lt hx.1, hx.2.trans_le h2⟩

end PoissonRefine
