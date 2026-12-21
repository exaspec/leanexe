module

public import Demos.ATC.Instruction
public import Verified.Reflect.Command
public import Verified.Wasi.ReflectValidity
public meta import Verified.Wasi.ReflectValidity

@[expose] public section

namespace Demos.ATC.Instruction

verified_compile (exports := [authority, completion, frequency, activation, exchange, method,
      follow, condition, checks, prefixType, lengthDue, distance, fullLength, route, limit,
      afterCrossing, progressive, urgency, approachHold, power, wash, proximity]) compiled :=
  [authority, completion, frequency, activation, exchange, method, follow, condition, checks,
      prefixType, lengthDue, distance, fullLength, route, limit, afterCrossing, progressive,
      urgency, approachHold, power, wash, proximity]

run_cmd _root_.Verified.Wasi.Reflect.emitValidity `compiled ``Demos.ATC.Instruction.compiled.module

end Demos.ATC.Instruction
