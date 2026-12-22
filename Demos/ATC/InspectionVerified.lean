module

public import Demos.ATC.InspectionWords
public import Verified.Reflect.Command
public import Verified.Wasi.ReflectValidity
public meta import Verified.Wasi.ReflectValidity

@[expose] public section

/-! The inspection module: `update`, `assess`, and `combine` take and return words, and call the
source functions `advance`, `fits`, `grade`, and `Grade.worse` on the decoded values.  The word
structures pass as their words in the order of their fields, and the source structures and
enumerations have the `Flat` instances that the compiled source functions take. -/

namespace Demos.ATC.Inspection

open LeanExe.Pipeline

set_option synthInstance.maxSize 4096

instance : Flat Kind UInt64 := ⟨fun x => x.ctorIdx.toUInt64⟩

instance : Flat Point UInt64 := ⟨fun x => x.ctorIdx.toUInt64⟩

instance : Flat Value UInt64 := ⟨fun x => x.ctorIdx.toUInt64⟩

instance : Flat Tag UInt64 := ⟨fun x => x.ctorIdx.toUInt64⟩

instance : Flat Grade UInt64 := ⟨fun x => x.ctorIdx.toUInt64⟩

instance : Flat Finding UInt64 := ⟨fun x => x.ctorIdx.toUInt64⟩

instance : Flat Key (Kind × UInt64 × UInt64) := ⟨fun k => (k.kind, k.id, k.other)⟩

instance : Flat Values (Value × Value × Value × Value × Value × Value × Value × Value × Value ×
    Value × Value × Value × Value × Value × Value × Value × Value × Value × Value × Value ×
    Value) :=
  ⟨fun s => (s.requires, s.present, s.content, s.retention, s.dated, s.familiarity, s.emergency,
    s.notam, s.pedestrians, s.discrepancy, s.qualified, s.category, s.safety, s.recipient,
    s.channel, s.removal, s.placement, s.materials, s.commencement, s.available,
    s.insufficient)⟩

instance : Flat Evidence (Key × Values × Bool × Bool × Bool × Bool × Bool) :=
  ⟨fun e => (e.key, e.values, e.raised, e.due, e.missed, e.acted, e.irregular)⟩

instance : Flat Act (Tag × Key × Point × Bool) := ⟨fun x => (x.tag, x.key, x.point, x.value)⟩

instance : Flat Airport (Value × Value × Value) := ⟨fun a => (a.covered, a.manual, a.designated)⟩

instance : Flat KeyWords (UInt64 × UInt64 × UInt64) := ⟨fun k => (k.kind, k.id, k.other)⟩

instance : Flat ValuesWords (UInt64 × UInt64 × UInt64 × UInt64 × UInt64 × UInt64 × UInt64 ×
    UInt64 × UInt64 × UInt64 × UInt64 × UInt64 × UInt64 × UInt64 × UInt64 × UInt64 × UInt64 ×
    UInt64 × UInt64 × UInt64 × UInt64) :=
  ⟨fun s => (s.requires, s.present, s.content, s.retention, s.dated, s.familiarity, s.emergency,
    s.notam, s.pedestrians, s.discrepancy, s.qualified, s.category, s.safety, s.recipient,
    s.channel, s.removal, s.placement, s.materials, s.commencement, s.available,
    s.insufficient)⟩

instance : Flat EvidenceWords (KeyWords × ValuesWords × UInt64 × UInt64 × UInt64 × UInt64 ×
    UInt64) :=
  ⟨fun e => (e.key, e.values, e.raised, e.due, e.missed, e.acted, e.irregular)⟩

instance : Flat ActWords (UInt64 × KeyWords × UInt64 × UInt64) :=
  ⟨fun x => (x.tag, x.key, x.point, x.value)⟩

instance : Flat AirportWords (UInt64 × UInt64 × UInt64) :=
  ⟨fun a => (a.covered, a.manual, a.designated)⟩

verified_compile (exports := [update, assess, combine])
    compiled :=
  [Value.note, Value.both, Value.negate, Value.ofFlag, Kind.inspected, Kind.reported,
   Kind.program, Kind.planned, Kind.standing, Kind.relayed, Key.answers, Point.action, Key.same,
   opens, Values.put, advance, Finding.duty, Finding.execution, dutyGrade, standardGrade,
   inspectionScope, noticeScope, elementScope, snowScope, reports, fits, scope, satisfaction,
   baseGrade, grade, Grade.worse,
   kindWord, kindOf, pointWord, pointOf, valueWord, valueOf, tagWord, tagOf, findingWord,
   findingOf, gradeWord, gradeOf, bit, flagOf, encodeKey, keyOf, sameKey, encodeValues, valuesOf,
   sameValues, encodeEvidence, evidenceOf, sameEvidence, encodeAct, actOf, sameAct, normAct,
   encodeAirport, airportOf, sameAirport, findingOk, gradeOk, airportOk, evidenceOk, actOk,
   update, assess, combine]

run_cmd _root_.Verified.Wasi.Reflect.emitValidity `compiled ``Demos.ATC.Inspection.compiled.module

end Demos.ATC.Inspection
