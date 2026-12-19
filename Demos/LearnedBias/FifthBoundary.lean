module

public import Demos.LearnedBias.Steps
public import Demos.LearnedBias.Inputs
import all Init.Data.Nat.Fold

@[expose] public section

/-!
The boundary of the fifth step, by the kernel's evaluation of the checker's steps at `N = 1024` and
`m = 1` on `earlyReject`, input that the checker itself rejects.  `earlyReject_statuses` records
the regime: the coefficients have status 3, the lifted field and the Fourier step status 1, and the
fifth step status 0 on the default zero inputs that the empty Fourier field gives.
`fifthStep_boundary` shows that the range below 1168 of `fifthStep_prefix` cannot shrink to 1167: a
pair that differs only in word 1167, the bias of channel 7 of the fifth layer, has equal Fourier
steps and different fifth steps, at the lower end of the value of channel 7 on cell 0, entry
`7 · 3 + 0`.  Both sides of the kernel's comparison hold the same term for the Fourier step of
`earlyReject`, by `fourierStep_prefix`.
-/

namespace LearnedBias

open Library.Numerics.Poisson.Learned (coefficients lifted fourierStep fifthStep)

/-- The statuses of the steps of `earlyReject` at `N = 1024` and `m = 1`. -/
theorem earlyReject_statuses :
    (coefficients earlyReject 1024).status = 3 ∧ (lifted earlyReject 1).status = 1 ∧
      (fourierStep earlyReject 1024 1).status = 1 ∧ (fifthStep earlyReject 1024 1).status = 0 := by
  decide +kernel

/-- A pair that differs only in word 1167 has equal Fourier steps, by `fourierStep_prefix`, and
different fifth steps, by the kernel.  The evaluation is at `N = 1024` and `m = 1`, three cells of
the mesh, on `earlyReject`, input that the checker rejects, whose fifth layer reads default zeros.
It shows that the fifth step reads word 1167, not how it behaves on accepted input. -/
theorem fifthStep_boundary :
    (∀ i : ℕ, i < 1167 → earlyReject[i]! = (earlyReject.set! 1167 1.0)[i]!) ∧
      fourierStep (earlyReject.set! 1167 1.0) 1024 1 = fourierStep earlyReject 1024 1 ∧
      (fifthStep (earlyReject.set! 1167 1.0) 1024 1).vlo[21]!.toBits ≠
        (fifthStep earlyReject 1024 1).vlo[21]!.toBits := by
  have agree : ∀ i : ℕ, i < 1167 → earlyReject[i]! = (earlyReject.set! 1167 1.0)[i]! :=
    fun i hi => by rw [Array.getElem!_set!_ne _ _ _ _ (by omega)]
  have e := fourierStep_prefix (Array.size_set! ..).symm (fun i hi => agree i (by omega)) 1024 1
  refine ⟨agree, e, ?_⟩
  unfold fifthStep
  rw [e]
  decide +kernel

#print axioms earlyReject_statuses
#print axioms fifthStep_boundary

end LearnedBias
