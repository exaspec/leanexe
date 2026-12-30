module

import Verified.Examples.Lines.Optimize
meta import Verified.Examples.Lines.Optimize

/-! Check the composed module path against the chained CLI output. -/

open Wasm LeanExe.Optimization Verified.Memory.Lines

private def compareFiles {R : Contract} (name : String) (pass : Pass R) (m : Module)
    (stage := "opt") : IO Unit := do
  let expected ← IO.FS.readBinFile ("build/mem-" ++ stage ++ "/" ++ name ++ ".wasm")
  let target ← IO.ofExcept (pass.run m)
  let encoded ← IO.ofExcept (Encoding.encode target)
  unless encoded == expected do throw (IO.userError (name ++ " in-memory output differs"))
  let input ← IO.FS.readBinFile ("build/mem-lines/" ++ name ++ "-source.wasm")
  let output ← IO.ofExcept (pass.runFile input)
  unless output == expected do throw (IO.userError (name ++ " composed file output differs"))

public def main : IO Unit := do
  compareFiles "histogram" Histogram.optimized Demos.RandomHistogram.compiled.module
  compareFiles "choice" Choice.optimized Demos.RandomChoice.compiled.module
  compareFiles "histogram" (Histogram.pass.compose advanced Direct.transfer)
    Demos.RandomHistogram.compiled.module "advanced"
  compareFiles "choice" (Choice.pass.compose advanced Choice.Shared.transfer)
    Demos.RandomChoice.compiled.module "advanced"
  compareFiles "histogram" (Histogram.pass.compose ranges Direct.transfer)
    Demos.RandomHistogram.compiled.module "ranges"
  compareFiles "choice" (Choice.pass.compose ranges Choice.Shared.transfer)
    Demos.RandomChoice.compiled.module "ranges"
  compareFiles "histogram" (Histogram.pass.compose aliases Direct.transfer)
    Demos.RandomHistogram.compiled.module "alias"
  compareFiles "choice" (Choice.pass.compose aliases Choice.Shared.transfer)
    Demos.RandomChoice.compiled.module "alias"
