import Verified.Memory.Optimize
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

private def rewrite (name : String) (bytes : ByteArray) : Except String (ByteArray × Nat) := do
  let m ← canonical bytes
  let [decl] := m.exports.filter (fun e => e.name == name)
    | throw s!"expected one function export named {name}"
  let p ← Verified.Memory.plan m decl.funcIdx
  let result ← Wasm.Encoding.encode p.output
  let _ ← canonical result
  return (result, p.bytes.length)

def main : List String → IO Unit
  | ["--leanexe-values", name, input, output] => do
    let bytes ← IO.FS.readBinFile input
    let (result, count) ← IO.ofExcept (rewrite name bytes)
    IO.FS.withFile output .writeNew fun handle => handle.write result
    IO.println s!"{name} now indexes a {count}-byte literal directly. Allocator effects change."
  | _ => throw (IO.userError
      "usage: Mem.lean --leanexe-values EXPORT INPUT.wasm NEW-OUTPUT.wasm")
