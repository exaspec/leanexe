module

public import Demos.ATC.Service
public import Verified.Reflect.Command
public import Verified.Wasi.ReflectValidity
public meta import Verified.Wasi.ReflectValidity

@[expose] public section

namespace Demos.ATC.Service

verified_compile (exports := [avoid, emergency, monitoring, assist, basis, preventive, traffic,
      abnormal, speed, maneuver, crossing, contact, outside, ash, tarmac]) compiled :=
  [avoid, emergency, monitoring, assist, basis, preventive, traffic, abnormal, speed, maneuver,
      crossing, contact, outside, ash, tarmac]

run_cmd _root_.Verified.Wasi.Reflect.emitValidity `compiled ``Demos.ATC.Service.compiled.module

end Demos.ATC.Service
