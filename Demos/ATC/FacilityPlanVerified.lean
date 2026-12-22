module

public import Demos.ATC.FacilityPlanWords
public import Verified.Reflect.Command
public import Verified.Wasi.ReflectValidity
public meta import Verified.Wasi.ReflectValidity

@[expose] public section

namespace Demos.ATC.FacilityPlan

open LeanExe.Pipeline

instance : Flat Reply1 (UInt64 × UInt64) := ⟨fun r => (r.id, r.a)⟩

instance : Flat Reply2 (UInt64 × UInt64 × UInt64) := ⟨fun r => (r.id, r.a, r.b)⟩

instance : Flat Reply3 (UInt64 × UInt64 × UInt64 × UInt64) := ⟨fun r => (r.id, r.a, r.b, r.c)⟩

instance : Flat Reply4 (UInt64 × UInt64 × UInt64 × UInt64 × UInt64) :=
  ⟨fun r => (r.id, r.a, r.b, r.c, r.d)⟩

instance : Flat Reply5 (UInt64 × UInt64 × UInt64 × UInt64 × UInt64 × UInt64) :=
  ⟨fun r => (r.id, r.a, r.b, r.c, r.d, r.e)⟩

verified_compile (exports := [nonvisibility, selection, factor, authority, opening, suggestion,
    report, waiver, reversion, smgcs, pofz, deicePlan, deiceContent, deiceTraining, deiceEvent,
    deiceRelease, deiceCapacity, deiceAdvice]) compiled :=
  [flag, bit, tag, imp, codeOf, nonvisibility, selection, factor, authority, opening, suggestion,
   report, waiver, reversion, smgcs, pofz, deicePlan, deiceContent, deiceTraining, deiceEvent,
   deiceRelease, deiceCapacity, deiceAdvice]

run_cmd _root_.Verified.Wasi.Reflect.emitValidity `compiled ``Demos.ATC.FacilityPlan.compiled.module

end Demos.ATC.FacilityPlan
