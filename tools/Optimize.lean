module

import LeanExe.Optimization.Profile
meta import LeanExe.Optimization.Profile

/-! Optimize one or more canonical LeanExe binaries. Inputs and outputs are
paired so a checked build can process its corpus in one Lean invocation. -/

open LeanExe.Optimization

private abbrev Run := ByteArray → Except String ByteArray

private def pairs (run : Run) : List String → IO Unit
  | [] => pure ()
  | source :: output :: rest => do
    let before ← IO.FS.readBinFile source
    let after ← IO.ofExcept (run before)
    IO.FS.withFile output .writeNew fun h => h.write after
    IO.println s!"{source}  {before.size} -> {after.size} bytes"
    pairs run rest
  | [_] => throw (IO.userError "missing output path")

public def main (args : List String) : IO Unit := do
  let (run, files) : Run × List String ← match args with
    | "--bounds" :: rest => pure ((bodyPass checkedBounds).runFile, rest)
    | "--loops" :: rest => pure ((bodyPass prepare).runFile, rest)
    | "--ranges" :: rest => pure (ranges.runFile, rest)
    | "--alias" :: rest => pure (aliases.runFile, rest)
    | "--advanced" :: rest => pure (advanced.runFile, rest)
    | "--smallest" :: rest => pure (smallest.runFile, rest)
    | flag :: rest => do
      if let some level := Level.parse flag then
        pure (level.pass.runFile, rest)
      else if flag.startsWith "-" then throw (IO.userError ("unknown option " ++ flag))
      else pure (peepholes.runFile, args)
    | [] => pure (peepholes.runFile, [])
  if files.isEmpty || files.length % 2 != 0 then
    throw (IO.userError ("usage: Optimize.lean [-O0|-O1|-O2|-O3|-Os|--bounds|--loops|--ranges|--alias|--advanced|--smallest] " ++
      "INPUT.wasm NEW-OUTPUT.wasm [INPUT OUTPUT ...]"))
  pairs run files
