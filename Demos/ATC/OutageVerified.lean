module

public import Demos.ATC.OutageWords
public import Verified.Reflect.Command
public import Verified.Wasi.ReflectValidity
public meta import Verified.Wasi.ReflectValidity

@[expose] public section

/-! The compiled outage evidence checks.  The state record passes between the listed functions as
words and Booleans, and the exports take and return only words. -/

namespace Demos.ATC.Outage.Words

open LeanExe.Pipeline

instance : Flat State (UInt64 × Bool × Bool × UInt64 × UInt64 × Bool × Bool × Bool × Bool × Bool ×
    Bool × Bool × Bool × Bool × Bool × Bool × Bool × Bool) :=
  ⟨fun s => (s.last, s.started, s.conflict, s.unable, s.zero, s.passed, s.carrierDone,
    s.carrierMay, s.contentDone, s.contentMay, s.closureDone, s.closureMay, s.inspectorDone,
    s.inspectorMay, s.restored, s.operated, s.closed, s.closedMay)⟩

verified_compile (exports := [outage, permit]) compiled :=
  [bit, packFacts, packDuties, unpack, stateOk, actOk, advance, step, duty, notifyWord, findings,
   outage, permit]

run_cmd _root_.Verified.Wasi.Reflect.emitValidity `compiled ``Demos.ATC.Outage.Words.compiled.module

end Demos.ATC.Outage.Words
