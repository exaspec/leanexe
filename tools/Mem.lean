import Verified.Memory.Optimize
import Verified.Memory.Close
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

private def rewrite (closed : Bool) (name : String) (bytes : ByteArray) :
    Except String (ByteArray × String) := do
  let m ← canonical bytes
  let [decl] := m.exports.filter (fun e => e.name == name)
    | throw s!"expected one function export named {name}"
  let (target, message) ← if closed then do
      let p ← Verified.Memory.leaf m decl.funcIdx
      pure (p.output name, s!"Extracted {name} as the only export, without runtime or memory.")
    else do
      let p ← Verified.Memory.plan m decl.funcIdx
      pure (p.output, s!"{name} now indexes a {p.bytes.length}-byte literal directly. Allocator effects change.")
  let result ← Wasm.Encoding.encode target
  let _ ← canonical result
  return (result, message)

private def process (closed : Bool) (name input output : String) : IO Unit := do
  let bytes ← IO.FS.readBinFile input
  let (result, message) ← IO.ofExcept (rewrite closed name bytes)
  IO.FS.withFile output .writeNew fun handle => handle.write result
  IO.println message

def main : List String → IO Unit
  | ["--leanexe-values", name, input, output] => process false name input output
  | ["--close", name, input, output] => process true name input output
  | _ => throw (IO.userError
      "usage: Mem.lean (--leanexe-values | --close) EXPORT INPUT.wasm NEW-OUTPUT.wasm")
