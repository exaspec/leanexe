module

public import Demos.ATC.Wildlife
public import Verified.Reflect.Command
public import Verified.Wasi.ReflectValidity
public meta import Verified.Wasi.ReflectValidity

@[expose] public section

/-! The compiled duties of 139.337: the exports `occurrence`, `plan`, `periodic`, `event`, and
`combine` of the word program in `Demos/ATC/Wildlife.lean`. -/

namespace Demos.ATC.Wildlife

open LeanExe.Pipeline

verified_compile (exports := [occurrence, plan, periodic, event, combine]) compiled :=
  [kand, kor, judged, gate, ev, actOk, due, check, bit, strikesOf, damagedOf, ingestedOf,
   observedOf, eventOf, trigger, conductorOf, contentsOf, contentWord, occurrenceOk, occurrence,
   planAll, planWord, afterSub, pgate, approvalOf, approvalFinding, afterApproval, planOk, plan,
   chainOk, tallyOk, reviewOk, coverageOf, coverageWord, periodic, event, combine]

run_cmd _root_.Verified.Wasi.Reflect.emitValidity `compiled ``Demos.ATC.Wildlife.compiled.module

end Demos.ATC.Wildlife
