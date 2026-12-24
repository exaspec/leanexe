module

public import Demos.ATC.Protection
public import Verified.Reflect.Command
public import Verified.Wasi.ReflectValidity
public meta import Verified.Wasi.ReflectValidity

@[expose] public section

namespace Demos.ATC.Protection

verified_compile (exports := [power, hold, traffic, integrity, glide, localizer, inner,
      advisory, axis, pofz, ocs, missed]) compiled :=
  [power, hold, traffic, integrity, glide, localizer, inner, advisory, axis, pofz, ocs, missed]

run_cmd _root_.Verified.Wasi.Reflect.emitValidity `compiled ``Demos.ATC.Protection.compiled.module

end Demos.ATC.Protection
