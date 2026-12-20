module

public import Demos.LearnedBias.OutputOverflow
import all Init.Data.Nat.Fold
import all Init.Data.BitVec.BasicAux

@[expose] public section

/-!
The last weight of the output layer against its bias, by the kernel's evaluation at `N = 1024` and
`m = 1` on `earlyReject` with 1 at word 1167, input that the checker itself rejects.  The bias of
channel 7 of the fifth layer makes that channel `tanh 1` after the sixth step, so that word 1175,
the output layer's weight on channel 7, changes the output.  A pair that differs only in word 1175
has equal sixth steps, by `sixthStep_prefix`, and different output steps, at the lower end of the
value on cell 0.  Both sides of the kernel's comparison hold the same sixth step.
-/

namespace LearnedBias

open Library.Numerics.Poisson.Learned (sixthStep outputStep)

/-- With 1 at word 1167, a pair that differs only in word 1175 has equal sixth steps and different
output steps.  The evaluation is at `N = 1024` and `m = 1`, three cells of the mesh, on
`earlyReject` with 1 at word 1167, input that the checker rejects. -/
theorem outputStep_weight_boundary :
    (∀ i : ℕ, i ≠ 1175 →
        (earlyReject.set! 1167 1.0)[i]! = ((earlyReject.set! 1167 1.0).set! 1175 1.0)[i]!) ∧
      sixthStep ((earlyReject.set! 1167 1.0).set! 1175 1.0) 1024 1 =
        sixthStep (earlyReject.set! 1167 1.0) 1024 1 ∧
      (outputStep ((earlyReject.set! 1167 1.0).set! 1175 1.0) 1024 1).vlo[0]!.toBits ≠
        (outputStep (earlyReject.set! 1167 1.0) 1024 1).vlo[0]!.toBits := by
  have agree : ∀ i : ℕ, i ≠ 1175 →
      (earlyReject.set! 1167 1.0)[i]! = ((earlyReject.set! 1167 1.0).set! 1175 1.0)[i]! :=
    fun i hi => by rw [Array.getElem!_set!_ne _ _ _ _ (Ne.symm hi)]
  have e := sixthStep_prefix (Array.size_set! ..).symm (fun i hi => agree i (by omega)) 1024 1
  refine ⟨agree, e, ?_⟩
  unfold outputStep
  rw [e]
  decide +kernel

#print axioms outputStep_weight_boundary

end LearnedBias
