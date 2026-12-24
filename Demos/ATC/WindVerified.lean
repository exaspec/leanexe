module

public import Demos.ATC.Wind
public import Verified.Reflect.Command
public import Verified.Wasi.ReflectValidity
public meta import Verified.Wasi.ReflectValidity

@[expose] public section

namespace Demos.ATC.Wind

verified_compile (exports := [bulletin, direct, boundary, specific, ribbon, oriented, line,
      outage, instruction, other, resume]) compiled :=
  [bulletin, direct, boundary, specific, ribbon, oriented, line, outage, instruction, other, resume]

run_cmd _root_.Verified.Wasi.Reflect.emitValidity `compiled ``Demos.ATC.Wind.compiled.module

end Demos.ATC.Wind
