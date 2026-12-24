module

public import Demos.ATC.Landing
public import Verified.Reflect.Command
public import Verified.Wasi.ReflectValidity
public meta import Verified.Wasi.ReflectValidity

@[expose] public section

namespace Demos.ATC.Landing

verified_compile (exports := [threshold, intersecting, anticipate, inform, alignment, unseen, turnoff, localTaxi, junction, request, low]) compiled :=
  [Spacing.srs, threshold, intersecting, anticipate, inform, alignment, unseen, turnoff, localTaxi, junction, request, low]

run_cmd _root_.Verified.Wasi.Reflect.emitValidity `compiled ``Demos.ATC.Landing.compiled.module

end Demos.ATC.Landing
