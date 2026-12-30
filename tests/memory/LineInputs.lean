module

import Verified.Examples.Lines.Histogram
import Verified.Examples.Lines.Choice
meta import Verified.Examples.Lines.Choice
meta import Verified.Examples.Lines.Histogram

open Wasm LeanExe.Optimization Verified.Memory.Lines

private def exercise {R : Contract} (name : String) (p : Pass R) (m : Module) : IO Unit := do
  let out ← IO.ofExcept (p.run m)
  let stem := "build/mem-lines/" ++ name
  IO.FS.writeBinFile (stem ++ "-source.wasm") (← IO.ofExcept (Encoding.encode m))
  IO.FS.writeBinFile (stem ++ "-memory.wasm") (← IO.ofExcept (Encoding.encode out))
  -- Mutate the helper, caller, allocator and a transitive callee separately.
  -- Each variant still validates as Wasm. No one of them is the proved input.
  let indices := if name == "choice" then [0, 6, 8, 9, 11, 12] else [0, 6, 8, 9]
  for index in indices do
    let some f := m.funcs[index]? | throw <| IO.userError "test index missing"
    let other := { m with funcs := m.funcs.set index { f with body := .nop :: f.body } }
    if (p.run other).isOk then throw <| IO.userError s!"accepted changed function {index}"
  if (p.run out).isOk then throw <| IO.userError "accepted a repeated transformation"

public def main : IO Unit := do
  exercise "histogram" Histogram.pass Demos.RandomHistogram.compiled.module
  exercise "choice" Choice.pass Demos.RandomChoice.compiled.module
