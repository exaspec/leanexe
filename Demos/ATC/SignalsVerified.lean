module

public import Demos.ATC.Signals
public import Verified.Reflect.Command
public import Verified.Wasi.ReflectValidity
public meta import Verified.Wasi.ReflectValidity

@[expose] public section

namespace Demos.ATC.Signals

verified_compile (exports := [meaningOf, communication, warning, acknowledge, position, scan,
      designation, alignment, priority, preference, stol, lengthReport, tailwind]) compiled :=
  [meaningOf, communication, warning, acknowledge, position, scan, designation, alignment,
      priority, preference, stol, lengthReport, tailwind]

run_cmd _root_.Verified.Wasi.Reflect.emitValidity `compiled ``Demos.ATC.Signals.compiled.module

end Demos.ATC.Signals
