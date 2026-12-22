module

public import Demos.ATC.ReopeningWords
public import Verified.Reflect.Command
public import Verified.Wasi.ReflectValidity
public meta import Verified.Wasi.ReflectValidity

@[expose] public section

namespace Demos.ATC.Reopening

open LeanExe.Pipeline

instance : Flat Reply (UInt64 × UInt64 × UInt64) := ⟨fun r => (r.code, r.closed, r.version)⟩

verified_compile (exports := [step]) compiled := [within, newer, valid, reopens, step]

run_cmd _root_.Verified.Wasi.Reflect.emitValidity `compiled ``Demos.ATC.Reopening.compiled.module

end Demos.ATC.Reopening
