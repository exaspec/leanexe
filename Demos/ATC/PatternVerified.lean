module

public import Demos.ATC.Pattern
public import Verified.Reflect.Command
public import Verified.Wasi.ReflectValidity
public meta import Verified.Wasi.ReflectValidity

@[expose] public section

namespace Demos.ATC.Pattern

verified_compile (exports := [phase, sequenceRule, optionUse, weather, communication,
      sameDirection, opposite, restricted, closedTraffic, overhead, overheadBreak,
      overheadFlight, practice, reports]) compiled :=
  [phase, sequenceRule, optionUse, weather, communication, sameDirection, opposite, restricted,
      closedTraffic, overhead, overheadBreak, overheadFlight, practice, reports]

run_cmd _root_.Verified.Wasi.Reflect.emitValidity `compiled ``Demos.ATC.Pattern.compiled.module

end Demos.ATC.Pattern
