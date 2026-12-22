module

public import Demos.ATC.Facilities
public import Verified.Reflect.Command
public import Verified.Wasi.ReflectValidity
public meta import Verified.Wasi.ReflectValidity

@[expose] public section

namespace Demos.ATC.Facilities

verified_compile (exports := [care, edge, hole, paving, material, slope, unpaved, depression,
      dimension, safetyArea, fixture, marking, signs, signLight, illumination, taxiLights,
      lights, upkeep, interference]) compiled :=
  [care, edge, hole, paving, material, slope, unpaved, depression, dimension, safetyArea,
      fixture, marking, signs, signLight, illumination, taxiLights, lights, upkeep,
      interference]

run_cmd _root_.Verified.Wasi.Reflect.emitValidity `compiled ``Demos.ATC.Facilities.compiled.module

end Demos.ATC.Facilities
