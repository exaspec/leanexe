module

public import Demos.ATC.RescueWords
public import Verified.Reflect.Command
public import Verified.Wasi.ReflectValidity
public meta import Verified.Wasi.ReflectValidity

@[expose] public section

/-! The compiled rescue and firefighting coverage checks.  The state records pass between the
listed functions as words and Booleans, and the exports take and return only words. -/

namespace Demos.ATC.Rescue.Words

open LeanExe.Pipeline

instance : Flat Loss (UInt64 × UInt64 × Bool × Bool × Bool × Bool × Bool × Bool × Bool × Bool ×
    Bool × UInt64 × UInt64 × UInt64) :=
  ⟨fun s => (s.start, s.last, s.started, s.restored, s.available, s.unavailable, s.regional,
    s.someCarriers, s.eachCarrier, s.authorized, s.conflict, s.response, s.restoration,
    s.restriction)⟩

instance : Flat Watch (UInt64 × UInt64 × Bool × Bool × Bool × Bool × Bool × Bool × Bool × Bool ×
    Bool × Bool) :=
  ⟨fun s => (s.alarm, s.last, s.alarmed, s.conflict, s.unidentified3, s.unidentified4, s.arrived,
    s.applied, s.within3, s.within4, s.covers3, s.covers4)⟩

instance : Flat Tally (UInt64 × UInt64 × Bool × Bool × Bool × Bool × Bool × Bool × Bool × Bool ×
    Bool) :=
  ⟨fun s => (s.alarm, s.last, s.some, s.alarmed, s.conflict, s.unidentified3, s.unidentified4,
    s.covers3, s.covers4, s.anyWithin3, s.allWithin4)⟩

verified_compile (exports := [capability, loss, drill, tally, verdict]) compiled :=
  [field, setField, fieldsOk, readiness, lo, hi, least, provLo, provHi, operation, emergency,
   capability, bit, packFlags, packPhase, unpackLoss, lossOk, past, soon, answered, mayAnswer,
   lossEvent, lossStep, lossFindings, loss, packWatch, unpackWatch, drillStep, drill, packTally,
   unpackTally, tallyStep, tally, verdictOf, verdict]

run_cmd _root_.Verified.Wasi.Reflect.emitValidity `compiled ``Demos.ATC.Rescue.Words.compiled.module

end Demos.ATC.Rescue.Words
