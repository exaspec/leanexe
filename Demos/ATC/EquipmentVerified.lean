module

public import Demos.ATC.Equipment
public import Verified.Reflect.Command
public import Verified.Wasi.ReflectValidity
public meta import Verified.Wasi.ReflectValidity

@[expose] public section

namespace Demos.ATC.Equipment

verified_compile (exports := [raised, endChoice, remain, cable, indication, availability, alarm,
      monitor, visible, unreliable]) compiled :=
  [raised, endChoice, remain, cable, indication, availability, alarm, monitor, visible, unreliable]

run_cmd _root_.Verified.Wasi.Reflect.emitValidity `compiled ``Demos.ATC.Equipment.compiled.module

end Demos.ATC.Equipment
