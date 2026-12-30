module

import LeanExe.Optimization.File
import Verified.Examples.Lines.Histogram
import Verified.Examples.Lines.Choice
meta import Verified.Examples.Lines.Choice
meta import Verified.Examples.Lines.Histogram

/-! Specialize the decimal renderer of a supported pure core. The profile
selects the certificate. The pass checks the entire decoded module. -/

open Verified.Memory.Lines

public def main : List String → IO Unit
  | [profile, input, output] => do
    let bytes ← IO.FS.readBinFile input
    let result ← IO.ofExcept <| match profile with
      | "choice" => Choice.pass.runFile bytes
      | "histogram" => Histogram.pass.runFile bytes
      | _ => .error "expected choice or histogram"
    IO.FS.withFile output .writeNew fun h => h.write result
    IO.println "Specialized render and its writer. The caller owns the returned bytes."
  | _ => throw <| IO.userError "usage: MemLines.lean (choice | histogram) INPUT.wasm NEW-OUTPUT.wasm"
