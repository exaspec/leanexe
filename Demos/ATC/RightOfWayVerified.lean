module

public import Demos.ATC.RightOfWay
public import Verified.Reflect.Command
public import Verified.Wasi.ReflectValidity
public meta import Verified.Wasi.ReflectValidity

@[expose] public section

/-! The compiled pilot tests: the exports of the word program in `Demos/ATC/RightOfWay.lean`. -/

namespace Demos.ATC.RightOfWay

open LeanExe.Pipeline

verified_compile (exports := [vigilance, giveWay, distress, rightHand, categories, headOn,
    overtaken, overtaking, landing, forcing, lower, cutIn, waterVessels, waterGiveWay, crossing,
    waterHeadOn, waterOvertaken, waterOvertaking, care, night, positionLights, parking, anchoring,
    anticollision, groundCritical]) compiled :=
  [bit, craft, course, yes, test, table, powered, outranks, vigilance, giveWay, distress, rightHand,
   categories, headOn, overtaken, overtaking, landing, forcing, lower, cutIn, waterVessels,
   waterGiveWay, crossing, waterHeadOn, waterOvertaken, waterOvertaking, care, night,
   positionLights, parking, anchoring, anticollision, groundCritical]

run_cmd _root_.Verified.Wasi.Reflect.emitValidity `compiled ``Demos.ATC.RightOfWay.compiled.module

end Demos.ATC.RightOfWay
