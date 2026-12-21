module

public import Demos.ATC.Vortex
public import Demos.ATC.Flat
public import Verified.Reflect.Command
public import Verified.Wasi.ReflectValidity
public meta import Verified.Wasi.ReflectValidity

@[expose] public section

namespace Demos.ATC.Vortex

open Words

verified_compile (exports := [geometry, seconds, elapsed, exception]) compiled :=
  [wakeSeconds, classOf, geometry, seconds, elapsed, exception]

run_cmd _root_.Verified.Wasi.Reflect.emitValidity `compiled ``Demos.ATC.Vortex.compiled.module

end Demos.ATC.Vortex
