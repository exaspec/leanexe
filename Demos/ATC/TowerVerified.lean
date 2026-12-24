module

public import Demos.ATC.TowerWords
public import Demos.ATC.IssuedVerified
public import Verified.Reflect.Command
public import Verified.Wasi.ReflectValidity
public meta import Verified.Wasi.ReflectValidity

@[expose] public section

namespace Demos.ATC.Tower

open LeanExe.Pipeline

instance : Flat SlotWords (UInt64 × UInt64 × UInt64 × UInt64 × UInt64 × UInt64 × UInt64 ×
    UInt64 × UInt64 × UInt64 × UInt64 × UInt64 × UInt64 × UInt64 × UInt64 × UInt64 × UInt64 ×
    UInt64 × UInt64 × UInt64 × UInt64) :=
  ⟨fun w => (w.opened, w.entered, w.clear, w.completed, w.cancelled, w.acknowledged, w.stopped,
    w.reported, w.occupying, w.seen, w.located, w.responsible, w.transferred, w.controller,
    w.uncertain, w.contested, w.judged, w.freshLocated, w.freshResponsible, w.known,
    w.granted)⟩

instance : Flat SlotB (Issued.Flags × Bool × Bool × Bool × Bool × Bool × UInt64 × Bool × Bool ×
    Bool × Bool × Bool × Bool × Bool) :=
  ⟨fun s => (s.duty, s.occupying, s.seen, s.located, s.responsible, s.transferred,
    s.controller, s.uncertain, s.contested, s.judged, s.freshLocated, s.freshResponsible,
    s.known, s.granted)⟩

instance : Flat SlotReply (UInt64 × UInt64 × SlotWords) := ⟨fun r => (r.id, r.code, r.words)⟩

instance : Flat PeriodReply (UInt64 × UInt64 × UInt64 × UInt64) :=
  ⟨fun r => (r.id, r.code, r.mode, r.recovered)⟩

instance : Flat SurveyReply (UInt64 × UInt64 × UInt64 × UInt64 × UInt64) :=
  ⟨fun r => (r.id, r.code, r.disputed, r.occupied, r.held)⟩

instance : Flat ReplyWords (UInt64 × UInt64 × UInt64 × UInt64 × UInt64 × UInt64) :=
  ⟨fun r => (r.id, r.code, r.status, r.free, r.unheld, r.granted)⟩

verified_compile (exports := [slot, period, account, survey, reply]) compiled :=
  [bit, isFlag, flag, slotValid, decode, encode, dropProgress, Issued.next,
   Issued.Flags.unresolved, holderB, controlsB, conflictedB, relevantB, readyB, towerFactB,
   Issued.factOf, stepB, paramsValid, flagParamValid, slot, invalidatesB, period, account,
   survey, reply]

run_cmd _root_.Verified.Wasi.Reflect.emitValidity `compiled ``Demos.ATC.Tower.compiled.module

end Demos.ATC.Tower
