module

public import Demos.ATC.Lahso
public import Verified.Reflect.Command
public import Verified.Wasi.ReflectValidity
public meta import Verified.Wasi.ReflectValidity

@[expose] public section

namespace Demos.ATC.Lahso

verified_compile (exports := [lengthTest, longDistance, configuration, geometry, condition,
      wind, resume, guidance, weather, point, bar, broadcast, crew, announcement, lesser,
      traffic, crossing]) compiled :=
  [elevationBand, feetNeeded, lengthTest, longDistance, configuration, geometry, condition,
      wind, resume, guidance, weather, point, bar, broadcast, crew, announcement, lesser,
      traffic, crossing]

run_cmd _root_.Verified.Wasi.Reflect.emitValidity `compiled ``Demos.ATC.Lahso.compiled.module

end Demos.ATC.Lahso
