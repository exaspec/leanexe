module

public import Demos.ATC.Words
public import LeanExe.Pipeline.Implements

@[expose] public section

/-! The verified compiler's word of a wake category is `Words.classWord`, A through I as 0
through 8.  The compiled module and every theorem that states the words of a category use
this instance. -/

namespace Demos.ATC

open LeanExe.Pipeline

instance : Flat WakeClass UInt64 := ⟨Words.classWord⟩

theorem flat_wakeClass (c : WakeClass) : (Flat.flat c : UInt64) = Words.classWord c := rfl

theorem flat_wakeClasses :
    [WakeClass.A, .B, .C, .D, .E, .F, .G, .H, .I].map (Flat.flat : WakeClass → UInt64) =
      [0, 1, 2, 3, 4, 5, 6, 7, 8] := by
  decide

#print axioms flat_wakeClasses

end Demos.ATC
