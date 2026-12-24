module

public import Demos.ATC.Journal
public import Verified.Reflect.Command
public import Verified.Wasi.ReflectValidity
public meta import Verified.Wasi.ReflectValidity

@[expose] public section

/-! The compiled comparison of records: the exports `feed` and `verdict` of the word program in
`Demos/ATC/Journal.lean`. -/

namespace Demos.ATC.Journal

open LeanExe.Pipeline

verified_compile (exports := [feed, verdict]) compiled :=
  [advance, reachable, verdict, feed]

run_cmd _root_.Verified.Wasi.Reflect.emitValidity `compiled ``Demos.ATC.Journal.compiled.module

end Demos.ATC.Journal
