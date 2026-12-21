module

public import Demos.ATC.Display
public import Verified.Reflect.Command
public import Verified.Wasi.ReflectValidity
public meta import Verified.Wasi.ReflectValidity

@[expose] public section

namespace Demos.ATC.Display

verified_compile (exports := [overlap, indicator, purpose, brief, augment, continuous, identify,
      spurious, suppress, recorded, heading, unidentified, assess, airborne, taxiway, paired,
      response]) compiled :=
  [overlap, indicator, purpose, brief, augment, continuous, identify, spurious, suppress,
      recorded, heading, unidentified, assess, airborne, taxiway, paired, response]

run_cmd _root_.Verified.Wasi.Reflect.emitValidity `compiled ``Demos.ATC.Display.compiled.module

end Demos.ATC.Display
