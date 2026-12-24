module

public import Verified.Memory.LinePass
public import Demos.RandomHistogram.Compiled

@[expose] public section

namespace Verified.Memory.Lines.Histogram

open Demos.RandomHistogram

set_option maxRecDepth 16384

theorem certificate : Direct renderSpec length Demos.RandomHistogram.compiled.module
    compiled.module :=
  ⟨(by decide +kernel), (by decide +kernel),
    ⟨_, Demos.RandomHistogram.render_callSpec⟩, callSpec⟩

def pass := linePass .histogram _ _ certificate

end Verified.Memory.Lines.Histogram
