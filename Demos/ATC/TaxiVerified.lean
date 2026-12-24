module

public import Demos.ATC.TaxiWords
public import Demos.ATC.TaxiIssue
public import Verified.Reflect.Command
public import Verified.Wasi.ReflectValidity
public meta import Verified.Wasi.ReflectValidity

@[expose] public section

/-! The taxi module: `taxi` checks one record of movement, and `issue` checks one crossing that a
clearance names.  Every structure passes as its words in the order of its fields. -/

namespace Demos.ATC.Taxi

open LeanExe.Pipeline

instance : Flat Words (UInt64 × UInt64 × UInt64 × UInt64 × UInt64 × UInt64 × UInt64 × UInt64 ×
    UInt64 × UInt64 × UInt64) :=
  ⟨fun w => (w.number, w.taken, w.present, w.crossed, w.due, w.dueRevision, w.dueOrdinal, w.clock,
    w.count, w.verdict, w.index)⟩

instance : Flat Entry (UInt64 × UInt64 × UInt64 × UInt64 × UInt64 × UInt64 × UInt64 × UInt64 ×
    UInt64 × UInt64 × UInt64 × UInt64 × UInt64 × UInt64 × UInt64 × UInt64 × UInt64 × UInt64) :=
  ⟨fun e => (e.tag, e.aircraft, e.time, e.first, e.second, e.flag, e.airport, e.strip, e.point,
    e.closed, e.grant, e.holder, e.revision, e.ordinal, e.grantAirport, e.grantStrip, e.grantPoint,
    e.source)⟩

instance : Flat Lookup (UInt64 × UInt64 × UInt64 × UInt64 × UInt64 × UInt64 × UInt64) :=
  ⟨fun k => (k.aircraft, k.kind, k.target, k.airport, k.strip, k.point, k.valid)⟩

instance : Flat Issue (UInt64 × UInt64 × UInt64 × UInt64 × UInt64 × UInt64 × UInt64 × UInt64 ×
    UInt64 × UInt64 × UInt64 × UInt64 × UInt64 × UInt64 × UInt64 × UInt64 × UInt64 × UInt64 ×
    UInt64 × UInt64 × UInt64 × UInt64 × UInt64 × UInt64 × UInt64) :=
  ⟨fun x => (x.issued, x.position, x.size, x.holder, x.revision, x.ordinal, x.airport, x.strip,
    x.point, x.aircraft, x.current, x.routed, x.routeAirport, x.routeStrip, x.routePoint,
    x.priorKnown, x.prior, x.ownKnown, x.own, x.approved, x.approval, x.previousAirport,
    x.previousStrip, x.measured, x.distance)⟩

verified_compile (exports := [taxi, issue]) compiled :=
  [Words.canonical, Lookup.inRange, Entry.wellFormed, judgeWords, Words.fail, moveWords,
   reviseWords, reportWords, advanceWords, taxi, issue]

run_cmd _root_.Verified.Wasi.Reflect.emitValidity `compiled ``Demos.ATC.Taxi.compiled.module

end Demos.ATC.Taxi
