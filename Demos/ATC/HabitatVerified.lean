module

public import Demos.ATC.Habitat
public import Verified.Reflect.Command
public import Verified.Wasi.ReflectValidity
public meta import Verified.Wasi.ReflectValidity

@[expose] public section

/-! The compiled links of 139.337 episodes: the exports `force`, `forceAt`, `seek`, `planLink`,
`claimPlan`, `eventLink`, `claimEvent`, `chainLink`, `claimChain`, and `unite` of the word program
in `Demos/ATC/Habitat.lean`. -/

namespace Demos.ATC.Habitat

open LeanExe.Pipeline

verified_compile (exports := [force, forceAt, seek, planLink, claimPlan, eventLink, claimEvent,
    chainLink, claimChain, unite]) compiled :=
  [actWords, either, atTime, agrees, force, forceAt, seek, planLink, claimPlan, eventLink,
   claimEvent, chainLink, claimChain, unite]

run_cmd _root_.Verified.Wasi.Reflect.emitValidity `compiled ``Demos.ATC.Habitat.compiled.module

end Demos.ATC.Habitat
