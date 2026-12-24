module

public import Demos.ATC.Fleet
public import Verified.Reflect.Command
public import Verified.Wasi.ReflectValidity
public meta import Verified.Wasi.ReflectValidity

@[expose] public section

namespace Demos.ATC.Fleet

verified_compile (exports := [carrierPeriod, lengthGroup, average, ordinary, classThree, groupA,
      groupB, complement, turret, agentRate, substitution, foam, communications, identification,
      readiness, transition, outputTest, agentChange, guidance, roads]) compiled :=
  [carrierPeriod, lengthGroup, average, ordinary, classThree, groupA, groupB, complement,
      turret, agentRate, substitution, foam, communications, identification, readiness,
      transition, outputTest, agentChange, guidance, roads]

run_cmd _root_.Verified.Wasi.Reflect.emitValidity `compiled ``Demos.ATC.Fleet.compiled.module

end Demos.ATC.Fleet
