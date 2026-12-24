module

public import Verified.Memory.LinePass
public import Demos.RandomChoice.Compiled

@[expose] public section

namespace Verified.Memory.Lines.Choice

open Demos.RandomChoice

set_option maxRecDepth 16384

theorem savings (xs : Array UInt64) :
    Demos.RandomChoice.compiled.render.bound xs =
      Verified.Bytes.allocationCost (textSize xs).toNat + 8 * (textSize xs).toNat + 56 := by
  rw [Demos.RandomChoice.compiled.render.bound_eq, Verified.blockCost_eq]
  omega

theorem certificate : Direct renderSpec textSize Demos.RandomChoice.compiled.render.bound
    Demos.RandomChoice.compiled.module compiled.module :=
  ⟨(by decide +kernel), (by decide +kernel),
    Demos.RandomChoice.render_callSpec, (fun xs => by rw [savings]; omega), callSpec⟩

def pass := linePass .choice _ _ certificate

end Verified.Memory.Lines.Choice
