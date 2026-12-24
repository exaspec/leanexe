module

public import Demos.ATC.ArrivalDutyWords
public import Verified.Reflect.Command
public import Verified.Wasi.ReflectValidity
public meta import Verified.Wasi.ReflectValidity

@[expose] public section

/-! The compiled arrival duties.  Every listed function takes and returns only words and
Booleans. -/

namespace Demos.ATC.ArrivalDuty.Words

open LeanExe.Pipeline

verified_compile (exports := [trigger, advisory, separation, visual, wind, assist]) compiled :=
  [fand, forW, bitFact, comm, appCode, catOk, listedW, requiredW, crossingLeaderW, vfrPairW, nearW,
   triggerOk, trigger, appFact, advisoryOk, advisory, radarW, ivW, intervalW, dutyW, separationOk,
   separation, visual, listedKind, windOk, wind, assistW, assist]

run_cmd _root_.Verified.Wasi.Reflect.emitValidity `compiled ``Demos.ATC.ArrivalDuty.Words.compiled.module

end Demos.ATC.ArrivalDuty.Words
