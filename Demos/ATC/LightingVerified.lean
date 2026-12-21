module

public import Demos.ATC.Lighting
public import Verified.Reflect.Command
public import Verified.Wasi.ReflectValidity
public meta import Verified.Wasi.ReflectValidity

@[expose] public section

namespace Demos.ATC.Lighting

verified_compile (exports := [emergency, missing, reil, slope, approach, flash, changeover,
      edge, closure, edgeChange, inform, turnoff, fixed]) compiled :=
  [emergency, missing, reil, slope, approach, flash, changeover, edge, closure, edgeChange,
      inform, turnoff, fixed]

run_cmd _root_.Verified.Wasi.Reflect.emitValidity `compiled ``Demos.ATC.Lighting.compiled.module

end Demos.ATC.Lighting
