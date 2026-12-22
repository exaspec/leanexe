module

public import Demos.ATC.ConditionsWords
public import Verified.Reflect.Command
public import Verified.Wasi.ReflectValidity
public meta import Verified.Wasi.ReflectValidity

@[expose] public section

namespace Demos.ATC.Conditions

open LeanExe.Pipeline

instance : Flat CondWords (UInt64 × UInt64 × UInt64 × UInt64) :=
  ⟨fun w => (w.version, w.pending, w.disordered, w.ever)⟩

instance : Flat ReportWords (UInt64 × UInt64 × UInt64 × UInt64 × UInt64 × UInt64) :=
  ⟨fun w => (w.revision, w.version, w.outcome, w.start, w.stop, w.received)⟩

instance : Flat RowWords (UInt64 × UInt64 × UInt64 × UInt64 × UInt64 × UInt64 × UInt64 ×
    UInt64 × UInt64 × UInt64) :=
  ⟨fun w => (w.revision, w.version, w.outcome, w.start, w.stop, w.received, w.conflict,
    w.forward, w.current, w.unsettled)⟩

instance : Flat NoticeWords (UInt64 × UInt64 × UInt64 × UInt64 × UInt64 × UInt64) :=
  ⟨fun w => (w.received, w.copied, w.confirmed, w.relayed, w.unreachable, w.notam)⟩

instance : Flat AdvisoryWords (UInt64 × UInt64 × UInt64) :=
  ⟨fun w => (w.opened, w.issued, w.earliest)⟩

instance : Flat PilotWords (UInt64 × UInt64 × UInt64 × UInt64) :=
  ⟨fun w => (w.stage, w.requested, w.improper, w.ownRisk)⟩

instance : Flat CondState (UInt64 × Bool × Bool) :=
  ⟨fun c => (c.version, c.recovered, c.disordered)⟩

instance : Flat Outcome UInt64 := ⟨fun o => o.ctorIdx.toUInt64⟩

instance : Flat Status UInt64 := ⟨fun s => s.ctorIdx.toUInt64⟩

instance : Flat Report (UInt64 × UInt64 × Outcome × UInt64 × UInt64 × UInt64) :=
  ⟨fun r => (r.revision, r.version, r.outcome, r.start, r.stop, r.received)⟩

instance : Flat RowState (Report × Bool × Bool × Bool × Bool) :=
  ⟨fun s => (s.report, s.conflict, s.forward, s.current, s.unsettled)⟩

instance : Flat CondReply (UInt64 × UInt64 × CondWords × UInt64) :=
  ⟨fun r => (r.id, r.code, r.words, r.disturb)⟩

instance : Flat RowReply (UInt64 × UInt64 × RowWords) := ⟨fun r => (r.id, r.code, r.words)⟩

instance : Flat StatusReply (UInt64 × UInt64 × UInt64) := ⟨fun r => (r.id, r.code, r.status)⟩

instance : Flat NoticeReply (UInt64 × UInt64 × NoticeWords × UInt64 × UInt64 × UInt64 × UInt64) :=
  ⟨fun r => (r.id, r.code, r.words, r.copy, r.confirm, r.relay, r.notam)⟩

instance : Flat AdvisoryReply (UInt64 × UInt64 × AdvisoryWords × UInt64) :=
  ⟨fun r => (r.id, r.code, r.words, r.status)⟩

instance : Flat PilotReply (UInt64 × UInt64 × PilotWords × UInt64 × UInt64 × UInt64 × UInt64 ×
    UInt64) :=
  ⟨fun r => (r.id, r.code, r.words, r.inform, r.deny, r.may, r.improper, r.ownRisk)⟩

verified_compile (exports := [condition, report, disturb, status, notice, advisory, pilot,
    decision]) compiled :=
  [bit, isFlag, condValid, condition, rowValid, report, disturb, flag, outcomeOf, condState,
   rowState, rowStatus, statusWord, statusCode, status, noticeValid,
   noticeStep, notice, advisoryValid, advisoryCode, advisory, pilotValid, pilotStep, pilot,
   decision]

run_cmd _root_.Verified.Wasi.Reflect.emitValidity `compiled ``Demos.ATC.Conditions.compiled.module

end Demos.ATC.Conditions
