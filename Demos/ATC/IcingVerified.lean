module

public import Demos.ATC.Icing
public import Verified.Reflect.Command
public import Verified.Wasi.ReflectValidity
public meta import Verified.Wasi.ReflectValidity

@[expose] public section

namespace Demos.ATC.Icing

verified_compile (exports := [hazard, adhering, route, program, personnel, ordinary, inspection,
      maximum]) compiled :=
  [hazard, adhering, route, program, personnel, ordinary, inspection, maximum]

run_cmd _root_.Verified.Wasi.Reflect.emitValidity `compiled ``Demos.ATC.Icing.compiled.module

end Demos.ATC.Icing
