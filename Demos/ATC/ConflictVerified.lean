module

public import Demos.ATC.Conflict
public import Verified.Reflect.Command
public import Verified.Wasi.ReflectValidity
public meta import Verified.Wasi.ReflectValidity

@[expose] public section

namespace Demos.ATC.Conflict

open Vortex (elapsed)

verified_compile (exports := [approach, elapsed, reading, start, gather, either]) compiled :=
  [approach, elapsed, finding, reading, rank, start, gather, orders, either]

run_cmd _root_.Verified.Wasi.Reflect.emitValidity `compiled ``Demos.ATC.Conflict.compiled.module

end Demos.ATC.Conflict
