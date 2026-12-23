import DirectX86.Coverage

def main (args : List String) : IO Unit := do
  let [src, dst] := args | throw <| IO.userError "usage: Pure.lean INPUT.wasm OUTPUT.o"
  let obj ← IO.ofExcept (LeanExe.X86.Native.Object.compilePure (← IO.FS.readBinFile src))
  IO.FS.writeBinFile dst obj
