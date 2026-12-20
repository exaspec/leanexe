module

public import Demos.LearnedBias.FifthBoundary
import all Init.Data.Nat.Fold

@[expose] public section

/-!
The boundary between the steps that `sixthStep_eq` equates and the output layer, by the kernel's
evaluation at `N = 1024` and `m = 1` on `earlyReject`, input that the checker itself rejects, whose
statuses `earlyReject_statuses` records.  A pair that differs only in word 1176 meets
`SameBelowLast`, has equal sixth steps by `sixthStep_eq`, and has different output steps, at the
lower end of the value on cell 0, so the equalities cannot extend to `outputStep`.  The test shows
that the output layer reads word 1176, not how it behaves on accepted input.
-/

namespace LearnedBias

open Library.Numerics.Poisson.Learned (sixthStep outputStep)

/-- A pair of `SameBelowLast` that differs in the last bias has equal sixth steps and different
output steps.  The evaluation is at `N = 1024` and `m = 1`, three cells of the mesh, on
`earlyReject`, input that the checker rejects. -/
theorem outputStep_boundary :
    SameBelowLast earlyReject (earlyReject.set! 1176 1.0) ∧
      sixthStep (earlyReject.set! 1176 1.0) 1024 1 = sixthStep earlyReject 1024 1 ∧
      (outputStep (earlyReject.set! 1176 1.0) 1024 1).vlo[0]!.toBits ≠
        (outputStep earlyReject 1024 1).vlo[0]!.toBits := by
  have h := sameBelowLast_set earlyReject_size 1.0
  refine ⟨h, sixthStep_eq h 1024 1, ?_⟩
  rw [outputStep_sameBelowLast h]
  decide +kernel

#print axioms outputStep_boundary

end LearnedBias
