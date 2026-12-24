module

public import Demos.ATC.VehicleStopWords
public import Verified.Reflect.Command
public import Verified.Wasi.ReflectValidity
public meta import Verified.Wasi.ReflectValidity

@[expose] public section

/-! The compiled post-stop check.  Its one export, `observe`, takes and returns only words. -/

namespace Demos.ATC.VehicleStop.Words

open LeanExe.Pipeline

verified_compile (exports := [observe]) compiled :=
  [nameMatch, both, takesRunway, tagOk, effect, bearing, next, reach, image, advance, outcome,
   requirement, breach, observe]

run_cmd (_root_.Verified.Wasi.Reflect.emitValidity `compiled
  ``Demos.ATC.VehicleStop.Words.compiled.module)

end Demos.ATC.VehicleStop.Words
