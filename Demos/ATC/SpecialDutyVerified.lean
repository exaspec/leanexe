module

public import Demos.ATC.SpecialDutyWords
public import Verified.Reflect.Command
public import Verified.Wasi.ReflectValidity
public meta import Verified.Wasi.ReflectValidity

@[expose] public section

namespace Demos.ATC.SpecialDuty

open LeanExe.Pipeline

instance : Flat Fact UInt64 := ⟨fun f => f.ctorIdx.toUInt64⟩

instance : Flat Code UInt64 := ⟨fun c => c.ctorIdx.toUInt64⟩

instance : Flat Duty UInt64 := ⟨fun d => d.ctorIdx.toUInt64⟩

instance : Flat Act UInt64 := ⟨fun a => a.ctorIdx.toUInt64⟩

instance : Flat Phase UInt64 := ⟨fun p => p.ctorIdx.toUInt64⟩

instance : Flat (Delivery Fact) (Fact × Fact × Fact × Fact × Fact × Fact) :=
  ⟨fun f => (f.applicable, f.addressed, f.first, f.second, f.closed, f.complete)⟩

instance : Flat (Delivery UInt64) (UInt64 × UInt64 × UInt64 × UInt64 × UInt64 × UInt64) :=
  ⟨fun f => (f.applicable, f.addressed, f.first, f.second, f.closed, f.complete)⟩

instance : Flat (Choice Fact) (Fact × Fact × Fact × Fact) :=
  ⟨fun f => (f.context, f.extended, f.feasible, f.issued)⟩

instance : Flat (Choice UInt64) (UInt64 × UInt64 × UInt64 × UInt64) :=
  ⟨fun f => (f.context, f.extended, f.feasible, f.issued)⟩

instance : Flat Luaw (UInt64 × UInt64 × UInt64 × UInt64) :=
  ⟨fun d => (d.plane, d.visit, d.lane, d.instruction)⟩

instance : Flat Note (Act × Luaw) := ⟨fun n => (n.act, n.about)⟩

instance : Flat NoteWords (UInt64 × Luaw) := ⟨fun n => (n.act, n.about)⟩

instance : Flat Reply (UInt64 × UInt64) := ⟨fun r => (r.id, r.code)⟩

instance : Flat FollowReply (UInt64 × UInt64 × UInt64) := ⟨fun r => (r.id, r.code, r.state)⟩

verified_compile (exports := [duty, prefer, follow, finding]) compiled :=
  [factOf, dutyOf, actOf, phaseOf, phaseWord, codeWord, isFact, dutyValid, dutyFacts, choiceValid,
   choiceFacts, Fact.and, Duty.composite, judge, weigh, Luaw.same, advance, verdict, duty, prefer,
   follow, finding]

run_cmd _root_.Verified.Wasi.Reflect.emitValidity `compiled ``Demos.ATC.SpecialDuty.compiled.module

end Demos.ATC.SpecialDuty
