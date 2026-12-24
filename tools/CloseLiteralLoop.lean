import Verified.Examples.MemoryLoop

/-! An example of a specialization selected by exact file identity. This
driver selects the scalar implementation only for the module it refines.
Keep this application-specific dependency out of the general extractor. -/

open Verified.Examples

def main : List String → IO Unit
  | [input, output] => do
    let supplied ← IO.FS.readBinFile input
    let expected ← IO.ofExcept (Wasm.Encoding.encode Literals.compiled.module)
    unless supplied == expected do
      throw (IO.userError "expected the unchanged Literals example")
    let p ← IO.ofExcept (Verified.Memory.leaf MemoryLoop.compiled.module 2)
    let bytes ← IO.ofExcept (Wasm.Encoding.encode (p.output "loop"))
    IO.FS.withFile output .writeNew fun h => h.write bytes
  | _ => throw (IO.userError "usage: CloseLiteralLoop.lean INPUT.wasm NEW-OUTPUT.wasm")
