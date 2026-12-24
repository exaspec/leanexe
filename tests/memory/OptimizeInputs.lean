module

import Verified.Examples.Lines.Optimize
meta import Verified.Examples.Lines.Optimize

/-! Check the composed module path against the chained CLI output. -/

open Wasm LeanExe.Optimization Verified.Memory.Lines

private def compareFiles {R : Contract} (name : String) (pass : Pass R) (m : Module) : IO Unit := do
  let expected ← IO.FS.readBinFile ("build/mem-opt/" ++ name ++ ".wasm")
  let target ← IO.ofExcept (pass.run m)
  let encoded ← IO.ofExcept (Encoding.encode target)
  unless encoded == expected do throw (IO.userError (name ++ " in-memory output differs"))
  let input ← IO.FS.readBinFile ("build/mem-lines/" ++ name ++ "-source.wasm")
  let output ← IO.ofExcept (pass.runFile input)
  unless output == expected do throw (IO.userError (name ++ " composed file output differs"))

public def main : IO Unit := do
  compareFiles "histogram" Histogram.optimized Demos.RandomHistogram.compiled.module
  compareFiles "choice" Choice.optimized Demos.RandomChoice.compiled.module
