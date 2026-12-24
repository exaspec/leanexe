import Verified.Examples.Literals
import Verified.Memory.Pack

/-! In-memory regression driver. Compare the result before serialization
with the standalone tool's transformation of the serialized input. -/

def main : List String → IO Unit
  | [output, intermediate] => do
    let m := Verified.Examples.Literals.compiled.module
    let mid ← IO.ofExcept ((Verified.Memory.packBody "loop").run m)
    let target ← IO.ofExcept (Verified.Memory.closeExport mid "loop")
    let bytes ← IO.ofExcept (Wasm.Encoding.encode target)
    let disk ← IO.FS.readBinFile output
    unless disk == bytes do
      throw (IO.userError "in-memory and file transformations differ")
    let packed ← IO.ofExcept (Wasm.Encoding.encode mid)
    IO.FS.withFile intermediate .writeNew fun h => h.write packed
    IO.println "In-memory and file transformations agree."
  | _ => throw (IO.userError "usage: CloseLiteralLoop.lean CLOSED.wasm NEW-INTERMEDIATE.wasm")
