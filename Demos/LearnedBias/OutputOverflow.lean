module

public import Demos.LearnedBias.OutputBias
import all Init.Data.Nat.Fold

@[expose] public section

/-!
The status of the output step is not preserved, by the kernel's evaluation at `N = 1024` and `m = 1`
on `earlyReject`, input that the checker itself rejects, whose statuses `earlyReject_statuses`
records.  With the largest finite word as the last bias, a pair meets `SameBelowLast`, and the
output step of `earlyReject` accepts while that of the other rejects: the output layer moves the
upper end of each sum one step outward, and the step from the largest finite word reaches `+∞`.
Both sides of the kernel's evaluation hold the same sixth step of `earlyReject`, by
`outputStep_sameBelowLast`.
-/

namespace LearnedBias

open Library.Numerics.Poisson.Learned (outputStep)

/-- With the largest finite word as the last bias, a pair of `SameBelowLast` has output steps of
status 0 and of another status.  The evaluation is at `N = 1024` and `m = 1`, three cells of the
mesh, on `earlyReject`, input that the checker rejects. -/
theorem outputStep_status :
    SameBelowLast earlyReject (earlyReject.set! 1176 largest) ∧
      (outputStep earlyReject 1024 1).status = 0 ∧
      (outputStep (earlyReject.set! 1176 largest) 1024 1).status ≠ 0 := by
  have h := sameBelowLast_set earlyReject_size largest
  refine ⟨h, ?_⟩
  rw [outputStep_sameBelowLast h]
  decide +kernel

#print axioms outputStep_status

end LearnedBias
