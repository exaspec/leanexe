import Verified.Memory.Pack
import LeanExe.Encoding.Modules
import LeanExe.Encoding.Decode

/-! Apply one rewrite to a trusted pure LeanExe file. Require canonical input:
the decoder skips custom sections, so blindly re-encoding could lose metadata.
The output must be a new file. Callers opt in to changed allocator
observations under the LeanExe value contract. -/

private def canonical (bytes : ByteArray) : Except String Wasm.Module := do
  let .ok m := Wasm.Encoding.decode bytes | throw "cannot decode LeanExe Wasm"
  let encoded ← Wasm.Encoding.encode m
  unless encoded == bytes do
    throw "expected the original LeanExe encoding without extra sections"
  return m

private inductive Mode where
  | lookup | close | pack

private def rewrite (mode : Mode) (name : String) (m : Wasm.Module) :
    Except String Wasm.Module := do
  match mode with
  | .lookup =>
    let index ← Verified.Memory.exportIndex m name
    Verified.Memory.optimize m index
  | .close => Verified.Memory.closeExport m name
  | .pack => Verified.Memory.packLoop m name

private def process (mode : Mode) (name input output : String) : IO Unit := do
  let m ← IO.ofExcept (canonical (← IO.FS.readBinFile input))
  let target ← IO.ofExcept (rewrite mode name m)
  let bytes ← IO.ofExcept (Wasm.Encoding.encode target)
  let _ ← IO.ofExcept (canonical bytes)
  IO.FS.withFile output .writeNew fun handle => handle.write bytes
  match mode with
  | .lookup => IO.println s!"{name} indexes static bytes directly. Allocator effects change."
  | .close => IO.println s!"Extracted {name} without runtime or memory."
  | .pack => IO.println s!"Packed the literal in {name} and removed the runtime and memory."

def main : List String → IO Unit
  | ["--leanexe-values", name, input, output] => process .lookup name input output
  | ["--close", name, input, output] => process .close name input output
  | ["--pack-loop", name, input, output] => process .pack name input output
  | _ => throw (IO.userError
      "usage: Mem.lean (--leanexe-values | --close | --pack-loop) EXPORT INPUT.wasm NEW-OUTPUT.wasm")
