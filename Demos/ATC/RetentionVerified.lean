module

public import Demos.ATC.Retention
public import Verified.Reflect.Command
public import Verified.Wasi.ReflectValidity
public meta import Verified.Wasi.ReflectValidity

@[expose] public section

/-! The compiled retention row: the export `retention` of the word program in
`Demos/ATC/Retention.lean`. -/

namespace Demos.ATC.Retention

open LeanExe.Pipeline

verified_compile (exports := [retention]) compiled :=
  [classMonths, against, both, term, contains, asked, general, training, reported, incident, mitigated,
   allowed, wellFormed, classFinding, disposition, retention]

run_cmd _root_.Verified.Wasi.Reflect.emitValidity `compiled ``Demos.ATC.Retention.compiled.module

end Demos.ATC.Retention
