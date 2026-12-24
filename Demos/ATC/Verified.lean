module

public import Demos.ATC.Flat
public import Verified.Reflect.Command
public import Verified.Wasi.ReflectValidity
public meta import Verified.Wasi.ReflectValidity

@[expose] public section

/-! The module exports the two word wrappers at indices 3 and 7.
The typed predicates and category decoder remain internal.  The validity
proof checks the complete module, including the runtime functions. -/

namespace Demos.ATC.Verified

open _root_.Demos.ATC.Words

verified_compile (exports := [crossing, wake]) compiled :=
  [crossingMet, crossing, wakeSeconds, wakeMet, classOf, wake]

run_cmd _root_.Verified.Wasi.Reflect.emitValidity `compiled ``Demos.ATC.Verified.compiled.module

end Demos.ATC.Verified
