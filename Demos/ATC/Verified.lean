module

public import Demos.ATC.Words
public import Verified.Reflect.Command
public import Verified.Wasi.ReflectValidity
public meta import Verified.Wasi.ReflectValidity

@[expose] public section

/-! The verified compiler's module of the crossing decision.  Function 2 is `Words.crossingMet`,
function 3 is its word wrapper `Words.crossing`, and the module exports `crossing` with the
runtime's `alloc` and `release`.  `crossingMet` stays internal.  The validity reflector proves
`compiled.validity`, the module's validity in the encoder's specification, function by function. -/

namespace Demos.ATC.Verified

open _root_.Demos.ATC.Words

verified_compile (exports := [crossing]) compiled := [crossingMet, crossing]

run_cmd _root_.Verified.Wasi.Reflect.emitValidity `compiled ``Demos.ATC.Verified.compiled.module

end Demos.ATC.Verified
