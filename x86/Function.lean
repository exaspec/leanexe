import DirectX86.Runtime

/-! Emit a System V AMD64 function, including its RET, as raw machine code. -/

def main (argv : List String) : IO Unit := do
  let [input, name, output] := argv
    | throw <| IO.userError "usage: Function.lean INPUT.wasm EXPORT OUTPUT.bin"
  let src ← IO.FS.readBinFile input
  let bytes ← IO.ofExcept (LeanExe.X86.Runtime.fromWasm src name)
  IO.FS.writeBinFile output (bytes.map UInt8.ofBitVec).toByteArray
