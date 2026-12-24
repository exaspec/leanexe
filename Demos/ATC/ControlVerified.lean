module

public import Demos.ATC.Readback
public import Verified.Reflect.Command
public import Verified.Wasi.ReflectValidity
public meta import Verified.Wasi.ReflectValidity

@[expose] public section

namespace Demos.ATC.Control

open Demos.ATC.Transfer Demos.ATC.Readback

verified_compile (exports := [handoff, readback, criteria]) compiled :=
  [has, grade, criteria, transferOK, handoff, readback]

run_cmd _root_.Verified.Wasi.Reflect.emitValidity `compiled ``Demos.ATC.Control.compiled.module

end Demos.ATC.Control
