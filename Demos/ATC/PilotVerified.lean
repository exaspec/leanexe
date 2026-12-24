module

public import Demos.ATC.Pilot
public import Verified.Reflect.Command
public import Verified.Wasi.ReflectValidity
public meta import Verified.Wasi.ReflectValidity

@[expose] public section

namespace Demos.ATC.Pilot

verified_compile (exports := [identifies, clearance, deviation, clarify, instruction, notify,
      priority, radar, cancelPlan, immediate, written, care, preflight, distance, duties,
      distraction, devices]) compiled :=
  [identifies, clearance, deviation, clarify, instruction, notify, priority, radar, cancelPlan,
      immediate, written, care, preflight, distance, duties, distraction, devices]

run_cmd _root_.Verified.Wasi.Reflect.emitValidity `compiled ``Demos.ATC.Pilot.compiled.module

end Demos.ATC.Pilot
