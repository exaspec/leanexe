module

import LeanExe.Optimization.Profile
import LeanExe.Encoding.Completeness.Writes
meta import LeanExe.Optimization.Profile
meta import LeanExe.Encoding.Completeness.Writes

/-! Compare each in-memory profile to the emitted files.  A body includes
its local declarations, final end, and encoded size.  Count the functions
exported as alloc and release separately from the remaining definitions. -/

open LeanExe.Optimization Wasm

private def bodies (fmt : Encoding.LocalFormat) (source : String) (m : Wasm.Module)
    (file : ByteArray) : IO (List (List UInt8)) := do
  let (sections, code, data) ← IO.ofExcept (fmt.encodeParts m)
  unless Encoding.assemble sections code data == file.data.toList do
    throw (IO.userError s!"{source}: in-memory module differs from the file")
  return code

public def main (levels : List String) : IO Unit := do
  let (grouped, levels) := match levels with
    | "--group-locals" :: rest => (true, rest)
    | _ => (false, levels)
  if levels.isEmpty then throw (IO.userError "expected at least one profile")
  IO.println "module,level,original_bytes,output_bytes,allocator_functions,allocator_before,\
    allocator_after,other_functions,other_changed,other_before,other_after"
  for row in ← IO.FS.lines "tests/verified/modules.txt" do
    let [_, _, name] := row.splitOn ":" | throw (IO.userError s!"bad registry row {row}")
    let file ← IO.FS.readBinFile s!"build/verified/{name}.wasm"
    let .ok m := Encoding.decode file | throw (IO.userError s!"{name}: cannot decode input")
    let canonical ← bodies Encoding.canonical name m file
    let runtime := (m.exports.filter fun e => e.name == "alloc" || e.name == "release").map (·.funcIdx)
    for flag in levels do
      let some level := Level.parse ("-" ++ flag) | throw (IO.userError s!"unknown level {flag}")
      let result ← IO.ofExcept (level.pass.run m)
      let standard ← IO.FS.readBinFile s!"build/optimized/{flag}/{name}.wasm"
      let optimized ← bodies Encoding.canonical s!"{flag} {name}" result standard
      let (beforeFile, original, output, rewritten) ← if grouped then do
        let file ← IO.FS.readBinFile s!"build/grouped/{flag}/{name}.wasm"
        let code ← bodies Encoding.Grouped.format s!"grouped {flag} {name}" result file
        pure (standard, optimized, file, code)
      else pure (file, canonical, standard, optimized)
      unless original.length == rewritten.length do
        throw (IO.userError s!"{name}: function count changed")
      let mut allocators := 0
      let mut allocBefore := 0
      let mut allocAfter := 0
      let mut before := 0
      let mut after := 0
      let mut changed := 0
      for a in original, b in rewritten, k in [0:original.length] do
        if runtime.contains (k + m.imports.length) then
          allocators := allocators + 1
          allocBefore := allocBefore + a.length
          allocAfter := allocAfter + b.length
        else
          before := before + a.length
          after := after + b.length
          if a != b then changed := changed + 1
      IO.println s!"{name},{flag},{beforeFile.size},{output.size},{allocators},{allocBefore},{allocAfter},\
        {original.length - allocators},{changed},{before},{after}"
