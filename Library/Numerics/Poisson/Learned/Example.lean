module

public import Library.Numerics.Poisson.Learned.Proof
import all Init.Data.Nat.Fold
import all Init.Data.BitVec.BasicAux

@[expose] public section

/-!
Examples of the learned operator's checker.  The kernel evaluates the input checks, which precede
every allocation and every numerical step: `example_short`, `example_grid`, and `example_boundary`
give status 1 for 1,176 parameter words, for `N = 48`, and for an upper proposal below 0 at `x = 1`,
and `example_valid` shows that `ValidLearned` holds for the zero network with the proposals
`±x(1 - x)` on four cells, so the hypotheses of the status clauses can hold.  `success_meaning`
states what a report of status 0 means for the exact solution `u⋆`: `50 B ≤ 1`, `|v - u⋆| ≤ B` on
`[0, 1]`, and the proposals bracket `u⋆` at the nodes.  `Stored.lean` evaluates the
comparison stage of the stored operator's accepted run.  Its result for the complete call assumes
an equation for the enclosure record.
-/

namespace Library.Numerics.Poisson.Learned

open CodeLib.IEEE64 (value)
open Library.Numerics.Poisson.Comparison (Report val)

/-- 1,176 parameter words: status 1 with node 0 and zero words. -/
theorem example_short :
    let r := learnedPoisson (Array.replicate 1176 0.0) #[0.0, 0.0] #[0.0, 0.0] 32
    r.status = 1 ∧ r.node = 0 ∧ r.bound.toBits = 0 ∧ r.nodal.toBits = 0 ∧ r.residual.toBits = 0 := by
  decide +kernel

/-- `N = 48` is not a power of two: status 1. -/
theorem example_grid :
    (learnedPoisson (Array.replicate 1177 0.0) #[0.0, 0.0] #[0.0, 0.0] 48).status = 1 := by
  decide +kernel

/-- An upper proposal below 0 at `x = 1`: status 1. -/
theorem example_boundary :
    (learnedPoisson (Array.replicate 1177 0.0) #[0.0, -1.0] #[0.0, -0.5] 32).status = 1 := by
  decide +kernel

set_option maxHeartbeats 2000000 in
/-- The zero network with the proposals `±x(1 - x)` on four cells and `N = 32` is valid input. -/
theorem example_valid :
    ValidLearned (Array.replicate 1177 0.0) #[0.0, -0.1875, -0.25, -0.1875, 0.0]
      #[0.0, 0.1875, 0.25, 0.1875, 0.0] 32 := by
  have h : shapeOk (Array.replicate 1177 0.0) #[0.0, -0.1875, -0.25, -0.1875, 0.0]
      #[0.0, 0.1875, 0.25, 0.1875, 0.0] 32 = true ∧
      entriesOk (Array.replicate 1177 0.0) #[0.0, -0.1875, -0.25, -0.1875, 0.0]
      #[0.0, 0.1875, 0.25, 0.1875, 0.0] = true := by decide +kernel
  exact (checks_iff (by simp) (by simp) (by simp)).mp h

/-- **The meaning of a report of status 0.**  For any input and any report that `LearnedSpec`
describes, such as the export's report under `learnedPoisson_master`, status 0 means `50 B ≤ 1`,
the prediction within `B` of the exact solution `u⋆` on `[0, 1]`, and the proposals around `u⋆` at
the nodes. -/
theorem success_meaning {P lo up : Array Float} {N : UInt64} {r : Report}
    (hr : LearnedSpec P lo up N r) (hs : r.status = 0) :
    50 * value r.bound.toBits ≤ 1 ∧
      (∀ x ∈ Set.Icc (0 : ℝ) 1, |prediction P x - exactSolution x| ≤ value r.bound.toBits) ∧
      ∀ i ≤ lo.size - 1, val lo i ≤ exactSolution ((i : ℝ) / (lo.size - 1 : ℕ)) ∧
        exactSolution ((i : ℝ) / (lo.size - 1 : ℕ)) ≤ val up i := by
  obtain ⟨-, -, -, -, -, -, h02, h0, -⟩ := hr
  obtain ⟨-, -, -, -, -, -, -, -, hu⟩ := h02 (Or.inl hs)
  obtain ⟨hn, hx⟩ := hu exactSolution exact_solves
  exact ⟨h0 hs, hx, hn⟩

end Library.Numerics.Poisson.Learned
