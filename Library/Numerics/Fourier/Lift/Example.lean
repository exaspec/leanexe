module

public import Library.Numerics.Fourier.Lift.JetProof
import all Init.Data.Nat.Fold
import all Init.Data.BitVec.BasicAux

@[expose] public section

/-!
A small positive example, by the kernel's evaluation of the programs.  For the singleton cell
`[1/4, 1/4]`, `forcingJet` is accepted in all three intervals, and `liftJet` of the parameters
`exParams`, weights `1/2`, biases 0, output weights `1/4`, and output biases 0, returns status 0.
With `forcingJet_spec` and `liftJet_channel`, the jets enclose the forcing and each channel of the
lifted field with their first two derivatives at `1/4`, so the premises of the jets' theorems hold
together with acceptance, and `liftExample_master` and `liftExample_exact` instantiate the relations
of the master and call theorems there.  The kernel's evaluation of `liftCoeffs` at `N = 32` evaluates the
lifted jets at 32 nodes and four transforms, and it exceeded the kernel's time limit at a resident
size of 18 GB, so no theorem here states a status of `liftCoeffs`.
-/

namespace Library.Numerics.Fourier.Lift

open CodeLib.IEEE64 (value)
open Library.Numerics.Interval.Jets

/-- Weights `1/2`, biases 0, output weights `1/4`, and output biases 0. -/
def exParams : Array Float :=
  Array.replicate 8 0.5 ++ Array.replicate 8 0.0 ++ Array.replicate 32 0.25 ++
    Array.replicate 4 0.0

set_option maxRecDepth 100000 in
/-- The forcing's jet at `1/4` is accepted, by the kernel's evaluation. -/
theorem forcingExample_accepted : Accepted (forcingJet 0.25 0.25) := by
  unfold Accepted
  decide +kernel

/-- The forcing's jet at `1/4` encloses `a`, `a'`, and `a''` there. -/
theorem forcingExample_jetOn : JetOn (forcingJet 0.25 0.25) (1 / 4) (1 / 4) forcing := by
  have h := (forcingJet_spec 0.25 0.25).2.2.2.2 forcingExample_accepted
  rwa [quarter_value.2] at h

set_option maxRecDepth 100000 in
/-- `liftJet` of `exParams` at `1/4` has status 0, by the kernel's evaluation. -/
theorem liftExample_accepted : (liftJet exParams 0.25 0.25).status = 0 := by
  decide +kernel

/-- Each channel of `liftJet exParams` at `1/4` encloses `field exParams c` with its first two
derivatives there. -/
theorem liftExample_channel (c : Fin 4) :
    JetOn (coordJet (liftJet exParams 0.25 0.25).vlo (liftJet exParams 0.25 0.25).vhi
      (liftJet exParams 0.25 0.25).d1lo (liftJet exParams 0.25 0.25).d1hi
      (liftJet exParams 0.25 0.25).d2lo (liftJet exParams 0.25 0.25).d2hi c) (1 / 4) (1 / 4)
      (field exParams c) := by
  have h := liftJet_channel (p := exParams) (by decide) liftExample_accepted c
  rwa [quarter_value.2] at h

/-- The master relation at the example: the jets enclose the four channels on the cell. -/
theorem liftExample_master : LiftJetSpec exParams 0.25 0.25 (liftJet exParams 0.25 0.25) :=
  liftJet_spec exParams 0.25 0.25 (by decide)

/-- The relation of the call theorem at the example: no step fails, and the exact result is the
affine map's. -/
theorem liftExample_exact :
    ¬LiftJetFails exParams 0.25 0.25 ∧ liftJet exParams 0.25 0.25 = liftAffine exParams 0.25 0.25 := by
  obtain ⟨⟨-, h3, -⟩, h1, h0⟩ := liftJet_exact exParams 0.25 0.25 (by decide)
  have hv : ValidParams exParams ∧ ValidCell 0.25 0.25 := by
    by_contra hv
    have := h3.mpr hv
    rw [liftExample_accepted] at this
    exact absurd this (by decide)
  refine ⟨fun hf => ?_, h0 liftExample_accepted⟩
  have := h1.mpr ⟨hv, hf⟩
  rw [liftExample_accepted] at this
  exact absurd this (by decide)

#print axioms liftExample_master
#print axioms liftExample_exact
#print axioms forcingExample_accepted
#print axioms forcingExample_jetOn
#print axioms liftExample_accepted
#print axioms liftExample_channel

end Library.Numerics.Fourier.Lift
