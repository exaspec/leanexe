module

public import Demos.ATC.LaneWords
public import Verified.Reflect.Command
public import Verified.Wasi.ReflectValidity
public meta import Verified.Wasi.ReflectValidity

@[expose] public section

/-! The lane module: `pickStep`, `currentBlocker`, `grant`, and `event` take and return words, and
call the source functions `reason`, `pick`, `blocker`, `admit`, and `release` on the decoded
values.  Every structure passes as its words in the order of its fields, and every enumeration as
its constructor's index. -/

namespace Demos.ATC.Lane

open LeanExe.Pipeline

instance : Flat End UInt64 := ⟨fun e => e.ctorIdx.toUInt64⟩

instance : Flat Clearance UInt64 := ⟨fun c => c.ctorIdx.toUInt64⟩

instance : Flat Exit UInt64 := ⟨fun e => e.ctorIdx.toUInt64⟩

instance : Flat Reason UInt64 := ⟨fun r => r.ctorIdx.toUInt64⟩

instance : Flat Clock (UInt64 × UInt64) := ⟨fun c => (c.now, c.limit)⟩

instance : Flat Choice (UInt64 × End) := ⟨fun ch => (ch.id, ch.side)⟩

instance : Flat State (Bool × UInt64 × End × Bool) :=
  ⟨fun s => (s.closed, s.holder, s.side, s.intruded)⟩

instance : Flat Request (UInt64 × End × Clearance × Bool × Bool × Bool × Exit × UInt64) :=
  ⟨fun x => (x.id, x.side, x.clearance, x.located, x.vehicle, x.ranked, x.exit, x.asOf)⟩

instance : Flat StateWords (UInt64 × UInt64 × UInt64 × UInt64) :=
  ⟨fun s => (s.closed, s.holder, s.side, s.intruded)⟩

instance : Flat ChoiceWords (UInt64 × UInt64) := ⟨fun ch => (ch.id, ch.side)⟩

instance : Flat RequestWords (UInt64 × UInt64 × UInt64 × UInt64 × UInt64 × UInt64 × UInt64 ×
    UInt64) :=
  ⟨fun x => (x.id, x.side, x.clearance, x.located, x.vehicle, x.ranked, x.exit, x.asOf)⟩

instance : Flat EventWords (UInt64 × UInt64 × UInt64) := ⟨fun e => (e.tag, e.id, e.side)⟩

verified_compile (exports := [pickStep, currentBlocker, grant, event]) compiled :=
  [End.other, reason, blocker, Request.choice, pick, admit, release, endWord, endOf, clearanceOf,
   exitOf, bit, Reason.code, stateOk, choiceOk, requestOk, eventOk, stateOf, encodeState,
   choiceOf, encodeChoice, requestOf, update, pickStep, currentBlocker, grant, event]

run_cmd _root_.Verified.Wasi.Reflect.emitValidity `compiled ``Demos.ATC.Lane.compiled.module

end Demos.ATC.Lane
