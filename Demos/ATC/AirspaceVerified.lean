module

public import Demos.ATC.Airspace
public import Verified.Reflect.Command
public import Verified.Wasi.ReflectValidity
public meta import Verified.Wasi.ReflectValidity

@[expose] public section

namespace Demos.ATC.Airspace

verified_compile (exports := [inbound, outbound, towerContact, lost, instrument, untowered,
      flaps, pattern, airplaneEntry, glide, slope, approach, climb, noise, deviation, bravo,
      floorRule, pilot, navigation, radio, surveillance]) compiled :=
  [inbound, outbound, towerContact, lost, instrument, untowered, flaps, pattern, airplaneEntry,
      glide, slope, approach, climb, noise, deviation, bravo, floorRule, pilot, navigation,
      radio, surveillance]

run_cmd _root_.Verified.Wasi.Reflect.emitValidity `compiled ``Demos.ATC.Airspace.compiled.module

end Demos.ATC.Airspace
