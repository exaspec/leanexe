module

public import Demos.ATC.Lineup
public import Verified.Reflect.Command
public import Verified.Wasi.ReflectValidity
public meta import Verified.Wasi.ReflectValidity

@[expose] public section

namespace Demos.ATC.Lineup

verified_compile (exports := [coexist, point, afterDark, concurrent, intersect, traffic, closest, adviseArrival, amend, additional, location, lengthWords, priorCrossing, delay, rolling, holdForWake]) compiled :=
  [coexist, point, afterDark, concurrent, intersect, traffic, closest, adviseArrival, amend, additional, location, lengthWords, priorCrossing, delay, rolling, holdForWake]

run_cmd _root_.Verified.Wasi.Reflect.emitValidity `compiled ``Demos.ATC.Lineup.compiled.module

end Demos.ATC.Lineup
