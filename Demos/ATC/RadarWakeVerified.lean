module

public import Demos.ATC.RadarWakeWords
public import Demos.ATC.Flat
public import Verified.Reflect.Command
public import Verified.Wasi.ReflectValidity
public meta import Verified.Wasi.ReflectValidity

@[expose] public section

/-! The radar wake module: `cell`, `distance`, `nowgt`, `approach`, `substitute`, `parallelIE`,
`matchNotice`, and `notice` take and return words, and call the source functions of
`Demos/ATC/RadarWake.lean` on the decoded values.  The wake categories use the `Flat` instance of
`Demos/ATC/Flat.lean`, A through I as 0 through 8; the other enumerations pass as the index of
their constructor. -/

namespace Demos.ATC.RadarWake

open LeanExe.Pipeline

instance : Flat Table UInt64 := ⟨fun x => x.ctorIdx.toUInt64⟩

instance : Flat Fact UInt64 := ⟨fun x => x.ctorIdx.toUInt64⟩

instance : Flat Distance UInt64 := ⟨fun x => x.ctorIdx.toUInt64⟩

instance : Flat Applicability UInt64 := ⟨fun x => x.ctorIdx.toUInt64⟩

instance : Flat Grade UInt64 := ⟨fun x => x.ctorIdx.toUInt64⟩

instance : Flat Clause UInt64 := ⟨fun x => x.ctorIdx.toUInt64⟩

instance : Flat Geometry UInt64 := ⟨fun x => x.ctorIdx.toUInt64⟩

instance : Flat Kind UInt64 := ⟨fun x => x.ctorIdx.toUInt64⟩

instance : Flat Note (Kind × UInt64 × UInt64) := ⟨fun n => (n.kind, n.aircraft, n.visit)⟩

instance : Flat Findings (Grade × Grade × Grade × Grade × Grade × Grade) :=
  ⟨fun x => (x.overall, x.clause, x.cell, x.method, x.authorization, x.timing)⟩

instance : Flat FindingsWords (UInt64 × UInt64 × UInt64 × UInt64 × UInt64 × UInt64) :=
  ⟨fun x => (x.overall, x.clause, x.cell, x.method, x.authorization, x.timing)⟩

verified_compile (exports := [cell, distance, nowgt, approach, substitute, parallelIE,
    matchNotice, notice])
    compiled :=
  [rowA, rowBD, rowC, rowI4, cell551, cell552, tableCell, compareBounds, assessDistance,
   nowgtMinimum, assessNowgt, assessApproach, Grade.worse, factGrade, absentGrade,
   Clause.substitutable, timingGrade, assessSubstitution, geometryOf, assessParallel, isSpecific,
   assessNotice, tableWord, tableOf, categoryWord, categoryOf, factWord, factOf, clauseWord,
   clauseOf, kindWord, kindOf, distanceWord, applicabilityWord, gradeWord, geometryWord, bit,
   tableOk, categoryOk, factOk, clauseOk, kindOk, flagOk, encodeFindings, unknownFindings, cell,
   distance, nowgt, approach, substitute, parallelIE, matchNotice, notice]

run_cmd _root_.Verified.Wasi.Reflect.emitValidity `compiled ``Demos.ATC.RadarWake.compiled.module

end Demos.ATC.RadarWake
