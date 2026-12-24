module

public import Verified.Memory.LinePass
public import Demos.RandomChoice.Compiled

@[expose] public section

namespace Verified.Memory.Lines.Choice

open Demos.RandomChoice

set_option maxRecDepth 16384

theorem certificate : Direct renderSpec textSize Demos.RandomChoice.compiled.module
    compiled.module :=
  ⟨(by decide +kernel), (by decide +kernel),
    ⟨_, Demos.RandomChoice.render_callSpec⟩, callSpec⟩

def pass := linePass .choice _ _ certificate

end Verified.Memory.Lines.Choice
