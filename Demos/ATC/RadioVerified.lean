module

public import Demos.ATC.Radio
public import Verified.Reflect.Command
public import Verified.Wasi.ReflectValidity
public meta import Verified.Wasi.ReflectValidity

@[expose] public section

namespace Demos.ATC.Radio

verified_compile (exports := [destination, frequency, timing, voice, monitor, retained, relay,
      remain, response, message, immediateMessage, abbreviation, weight, distinguish,
      supervisor, identity, registration, carrier, foreignRegistry, foreignService, taxiId,
      ambulance, pilotName, assignment, associate, markings]) compiled :=
  [destination, frequency, timing, voice, monitor, retained, relay, remain, response, message,
      immediateMessage, abbreviation, weight, distinguish, supervisor, identity, registration,
      carrier, foreignRegistry, foreignService, taxiId, ambulance, pilotName, assignment,
      associate, markings]

run_cmd _root_.Verified.Wasi.Reflect.emitValidity `compiled ``Demos.ATC.Radio.compiled.module

end Demos.ATC.Radio
