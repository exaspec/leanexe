module

public import Demos.ATC.Intensity
public import Verified.Reflect.Command
public import Verified.Wasi.ReflectValidity
public meta import Verified.Wasi.ReflectValidity

@[expose] public section

namespace Demos.ATC.Intensity

verified_compile (exports := [three, slope, path, als, rail, unstaffed, high, medium, taxi,
      exceptional]) compiled :=
  [three, slope, path, als, rail, unstaffed, high, medium, taxi, exceptional]

run_cmd _root_.Verified.Wasi.Reflect.emitValidity `compiled ``Demos.ATC.Intensity.compiled.module

end Demos.ATC.Intensity
