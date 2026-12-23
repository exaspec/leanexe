import DirectX86.Object
import DirectX86.StateModule

open Wasm LeanExe.X86.Native LeanExe.X86.StateModule

def main (argv : List String) : IO Unit := do
  let [dir] := argv | throw <| IO.userError "expected directory"
  let root : System.FilePath := dir
  IO.FS.createDirAll root
  let bytes ← IO.ofExcept (Encoding.encode sample)
  IO.FS.writeBinFile (root / "state.wasm") bytes
  let obj ← IO.ofExcept (Object.compileObject bytes)
  IO.FS.writeBinFile (root / "state.o") obj
  for body in [[Instruction.drop], [.br 1], [.call 30], [.constI64 3, .localSet 1],
      [.constI64 3, .load64 0], [.const 1, .constI64 1, .addI64], [.globalGet 5],
      [.constI64 2, .block 0 0 [.drop] [] []], [.constI64 2, .globalSet 0]] do
    let bad := { sample with funcs := [{ body }], globals := [{init := .i64 0, isMut := false}] }
    if (LeanExe.X86.Native.compile bad).isOk then
      throw <| IO.userError s!"accepted malformed program {repr body}"
  let (_, image) ← IO.ofExcept (LeanExe.X86.Native.fromWasm bytes)
  for bad in [{ sample with globalExports := [("pair", 0)] },
      { sample with memoryExports := [("wrong", 1)] },
      { sample with globalExports := [("wrong", 3)] },
      { sample with tableExports := [("wrong", 1)] }] do
    if (Object.describe bad image).isOk then
      throw <| IO.userError "accepted duplicate or invalid export"
