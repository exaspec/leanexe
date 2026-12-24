module

public import Demos.ATC.SampleAge
public import Verified.Reflect.Command
public import Verified.Wasi.ReflectValidity
public meta import Verified.Wasi.ReflectValidity

@[expose] public section

namespace Demos.ATC.Footprint

verified_compile (exports := [footprint, sampleAge]) compiled :=
  [footprint, sampleAge]

run_cmd _root_.Verified.Wasi.Reflect.emitValidity `compiled ``Demos.ATC.Footprint.compiled.module

end Demos.ATC.Footprint
