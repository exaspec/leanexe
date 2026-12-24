module

public import Demos.ATC.IssuedStop
public import Verified.Reflect.Command
public import Verified.Wasi.ReflectValidity
public meta import Verified.Wasi.ReflectValidity

@[expose] public section

namespace Demos.ATC.Issued

open LeanExe.Pipeline

instance : Flat Flags (Bool × Bool × Bool × Bool × Bool × Bool × Bool × Bool) :=
  ⟨fun s => (s.opened, s.entered, s.clear, s.completed, s.cancelled, s.acknowledged,
    s.stopped, s.reported)⟩

instance : Flat Fact UInt64 := ⟨fun f => f.ctorIdx.toUInt64⟩

verified_compile (exports := [observe, unresolved, strip, closeStop]) compiled :=
  [Flags.due, next, pack, unpack, Flags.reachable, valid, factOf, observe, unresolved,
   slotCode, strip, closeStop]

run_cmd _root_.Verified.Wasi.Reflect.emitValidity `compiled ``Demos.ATC.Issued.compiled.module

end Demos.ATC.Issued
