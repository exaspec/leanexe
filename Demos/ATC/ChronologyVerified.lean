module

public import Demos.ATC.Chronology
public import Verified.Reflect.Command
public import Verified.Wasi.ReflectValidity
public meta import Verified.Wasi.ReflectValidity

@[expose] public section

namespace Demos.ATC.Chronology

verified_compile (exports := [possible, assignable]) compiled :=
  [possible, assignable]

run_cmd _root_.Verified.Wasi.Reflect.emitValidity `compiled ``Demos.ATC.Chronology.compiled.module

end Demos.ATC.Chronology
