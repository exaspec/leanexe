module

import LeanExe.Optimization.Peephole
meta import LeanExe.Optimization.Peephole

/-! Optimize one or more canonical LeanExe binaries. Inputs and outputs are
paired so a checked build can process its corpus in one Lean invocation. -/

private def process (source output : String) : IO Unit := do
  let before ← IO.FS.readBinFile source
  let after ← IO.ofExcept (LeanExe.Optimization.peepholes.runFile before)
  IO.FS.withFile output .writeNew fun h => h.write after
  IO.println s!"{source}  {before.size} -> {after.size} bytes"

private def pairs : List String → IO Unit
  | [] => pure ()
  | src :: dst :: rest => do
    process src dst
    pairs rest
  | [_] => throw (IO.userError "missing output path")

public def main (args : List String) : IO Unit := do
  if args.isEmpty || args.length % 2 != 0 then
    throw (IO.userError "usage: Optimize.lean INPUT.wasm NEW-OUTPUT.wasm [INPUT OUTPUT ...]")
  pairs args
