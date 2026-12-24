module

public import Demos.ATC.Stream
public import Verified.Reflect.Command
public import Verified.Wasi.ReflectValidity
public meta import Verified.Wasi.ReflectValidity

@[expose] public section

namespace Demos.ATC.Stream

open LeanExe.Pipeline

instance : Flat Fields (UInt64 × UInt64 × UInt64 × UInt64 × UInt64 × UInt64 ×
    UInt64 × UInt64 × UInt64 × UInt64) :=
  ⟨fun w => (w.airport, w.strip, w.point, w.aircraft, w.issuer, w.controller,
    w.departureAirport, w.departureStrip, w.departureAircraft, w.operation)⟩

instance : Flat State (Bool × Bool × Bool × Bool × Bool × Bool × Bool × Bool) :=
  ⟨fun s => (s.approved, s.passed, s.readbackDue, s.issued, s.clear, s.reported,
    s.reserved, s.gap)⟩

instance : Flat Decision UInt64 := ⟨fun d => d.ctorIdx.toUInt64⟩

verified_compile (exports := [transition]) compiled :=
  [Fields.valid, Fields.samePoint, Fields.sameCrossing, Fields.sameDeparture,
   Fields.samePlan, Fields.sameHold, Fields.nextDeparture, checkCross, code,
   proposal, offerCross, report, reserve, advance, unpack, pack, transition]

run_cmd _root_.Verified.Wasi.Reflect.emitValidity `compiled ``Demos.ATC.Stream.compiled.module

end Demos.ATC.Stream
