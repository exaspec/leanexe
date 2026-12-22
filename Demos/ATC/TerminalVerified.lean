module

public import Demos.ATC.Terminal
public import Verified.Reflect.Command
public import Verified.Wasi.ReflectValidity
public meta import Verified.Wasi.ReflectValidity

@[expose] public section

/-! The compiled separation amendments: the exports `visual`, `tower`, `pilot`, `exchange`,
`joint`, `wake`, `advisory`, `multiple`, `overtake`, and `radar` of the word program in
`Demos/ATC/Terminal.lean`. -/

namespace Demos.ATC.Terminal

open LeanExe.Pipeline

verified_compile (exports := [visual, tower, pilot, exchange, joint, wake, advisory, multiple,
    overtake, radar]) compiled :=
  [top, bad, eand, eor, enot, ebool, need, gate, rank, join, busy, is, pairs, applies, uses,
   asMethod, basicOr, visual, tower, pilot, wake, advisory, multiple, overtake, radar, eventOk,
   nextA, nextB, exchange, needDigit, boolDigit, gateDigit, commonOk, commonVerdict, towerOk,
   pilotOk, methodOk, methodVerdict, joint]

run_cmd _root_.Verified.Wasi.Reflect.emitValidity `compiled ``Demos.ATC.Terminal.compiled.module

end Demos.ATC.Terminal
