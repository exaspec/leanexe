module

public import Demos.ATC.RunwayUse
public import Verified.Reflect.Command
public import Verified.Wasi.ReflectValidity
public meta import Verified.Wasi.ReflectValidity

@[expose] public section

/-! The runway use module: each export takes words and returns one word, 1 met, 2 failed, or 0
malformed, and computes the word function of `Demos/ATC/RunwayUse.lean`.  The enumerations pass
inside the module as the index of their constructor. -/

namespace Demos.ATC.RunwayUse

open LeanExe.Pipeline

instance : Flat Combination UInt64 := ⟨fun x => x.ctorIdx.toUInt64⟩

instance : Flat Item UInt64 := ⟨fun x => x.ctorIdx.toUInt64⟩

instance : Flat Change UInt64 := ⟨fun x => x.ctorIdx.toUInt64⟩

instance : Flat Entry UInt64 := ⟨fun x => x.ctorIdx.toUInt64⟩

instance : Flat Frequency UInt64 := ⟨fun x => x.ctorIdx.toUInt64⟩

instance : Flat Aid UInt64 := ⟨fun x => x.ctorIdx.toUInt64⟩

verified_compile (exports := [combination, supervision, simultaneous, basis, landing,
    directiveItem, osReview, nightIntersection, dailyEntry, submission, changeNotice, approval,
    annualReview, runwayDirective, authorization, memoryAid, exception, coordinator, performance,
    diagrams, exitDirective])
    compiled :=
  [flag, yes, grade, combinationWord, itemWord, changeWord, entryWord, frequencyWord, aidWord,
   combinationOf, itemOf, changeOf, entryOf, frequencyOf, aidOf, combinationOk, itemOk, changeOk,
   entryOk, frequencyOk, aidOk, permitted, entered, onFrequency, combination, supervision,
   simultaneous, basis, landing, directiveItem, osReview, nightIntersection, dailyEntry,
   submission, changeNotice, approval, annualReview, runwayDirective, authorization, memoryAid,
   exception, coordinator, performance, diagrams, exitDirective]

run_cmd _root_.Verified.Wasi.Reflect.emitValidity `compiled ``Demos.ATC.RunwayUse.compiled.module

end Demos.ATC.RunwayUse
