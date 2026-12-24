module

public import Demos.ATC.Safeguards
public import Verified.Reflect.Command
public import Verified.Wasi.ReflectValidity
public meta import Verified.Wasi.ReflectValidity

@[expose] public section

namespace Demos.ATC.Safeguards

verified_compile (exports := [obstruction, aidConstruction, aidSecurity, signals, publicEntry,
      blast, workArea, workAccess, aidArea, marking, lighting, utilities,
      restriction]) compiled :=
  [obstruction, aidConstruction, aidSecurity, signals, publicEntry, blast, workArea, workAccess,
      aidArea, marking, lighting, utilities, restriction]

run_cmd _root_.Verified.Wasi.Reflect.emitValidity `compiled ``Demos.ATC.Safeguards.compiled.module

end Demos.ATC.Safeguards
