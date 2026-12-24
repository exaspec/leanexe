module

public import Demos.ATC.Findings
public import Verified.Reflect.Command
public import Verified.Wasi.ReflectValidity
public meta import Verified.Wasi.ReflectValidity

@[expose] public section

namespace Demos.ATC.Findings

verified_compile (exports := [combine, requireRow, deadline]) compiled :=
  [combine, requireRow, deadline]

run_cmd _root_.Verified.Wasi.Reflect.emitValidity `compiled ``Demos.ATC.Findings.compiled.module

end Demos.ATC.Findings
