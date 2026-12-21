module

public import Demos.ATC.StatusLights
public import Verified.Reflect.Command
public import Verified.Wasi.ReflectValidity
public meta import Verified.Wasi.ReflectValidity

@[expose] public section

namespace Demos.ATC.StatusLights

verified_compile (exports := [current, scan, shutdown, reissue, operational, requested]) compiled :=
  [current, scan, shutdown, reissue, operational, requested]

run_cmd _root_.Verified.Wasi.Reflect.emitValidity `compiled ``Demos.ATC.StatusLights.compiled.module

end Demos.ATC.StatusLights
