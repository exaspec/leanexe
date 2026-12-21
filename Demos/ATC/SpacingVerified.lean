module

public import Demos.ATC.SpacingProof
public import Verified.Reflect.Command
public import Verified.Wasi.ReflectValidity
public meta import Verified.Wasi.ReflectValidity

@[expose] public section

namespace Demos.ATC.Spacing

verified_compile (exports := [srs, same, converge, paths]) compiled :=
  [srs, same, converge, paths]

run_cmd _root_.Verified.Wasi.Reflect.emitValidity `compiled ``Demos.ATC.Spacing.compiled.module

end Demos.ATC.Spacing
