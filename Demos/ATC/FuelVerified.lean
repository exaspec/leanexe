module

public import Demos.ATC.Fuel
public import Verified.Reflect.Command
public import Verified.Wasi.ReflectValidity
public meta import Verified.Wasi.ReflectValidity

@[expose] public section

/-! The compiled duties of 139.321: the exports `program`, `interval`, `record`, `supervisor`,
and `incident` of the word program in `Demos/ATC/Fuel.lean`. -/

namespace Demos.ATC.Fuel

open LeanExe.Pipeline

verified_compile (exports := [program, interval, record, supervisor, incident]) compiled :=
  [judged, due, actOk, item, fits, summary, program, rank, worse, training, effective, chainOk,
   intervalOk, interval, recordOk, record, standing, better, enrolledAs, accOk, supervisorOk,
   provision, completes, supervisor, incidentOk, incident]

run_cmd _root_.Verified.Wasi.Reflect.emitValidity `compiled ``Demos.ATC.Fuel.compiled.module

end Demos.ATC.Fuel
