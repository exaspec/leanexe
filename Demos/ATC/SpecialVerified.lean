module

public import Demos.ATC.Special
public import Verified.Reflect.Command
public import Verified.Wasi.ReflectValidity
public meta import Verified.Wasi.ReflectValidity

@[expose] public section

namespace Demos.ATC.Special

verified_compile (exports := [taxi, proximity, permission, downwind, pad, simultaneous,
      waterDeparture, waterArrival]) compiled :=
  [taxi, proximity, permission, downwind, pad, simultaneous, waterDeparture, waterArrival]

run_cmd _root_.Verified.Wasi.Reflect.emitValidity `compiled ``Demos.ATC.Special.compiled.module

end Demos.ATC.Special
