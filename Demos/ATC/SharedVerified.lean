module

public import Demos.ATC.Shared
public import Demos.ATC.StepVerified
public import Verified.Reflect.Command
public import Verified.Wasi.ReflectValidity
public meta import Verified.Wasi.ReflectValidity

@[expose] public section

/-! The shared export uses the `Flat` instances of `Fields`, `State`, and
`Decision` that `Demos.ATC.StepVerified` declares, so that a module that
imports both compilations sees one representation of each type. -/

namespace Demos.ATC.Shared

open LeanExe.Pipeline

instance : Flat Slot (UInt64 × UInt64 × UInt64 × UInt64) :=
  ⟨fun x => (x.tag, x.episode, x.aircraft, x.operation)⟩

verified_compile (exports := [shared]) compiled :=
  [Stream.Fields.valid, Stream.Fields.samePoint, Stream.Fields.sameCrossing,
   Stream.Fields.sameDeparture, Stream.Fields.samePlan, Stream.Fields.sameHold,
   Stream.Fields.nextDeparture, checkCross, Stream.code, Stream.proposal, Stream.offerCross,
   Stream.report, Stream.reserve, Stream.advance, Stream.unpack, Stream.pack, Stream.transition,
   Slot.canonical, releaseSlot, commitSlot, shared]

run_cmd _root_.Verified.Wasi.Reflect.emitValidity `compiled ``Demos.ATC.Shared.compiled.module

end Demos.ATC.Shared
