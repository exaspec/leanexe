import DirectX86.ControlCompiler

def main (args : List String) : IO Unit := do
  let [src, dst] := args | throw <| IO.userError "usage: Checked.lean INPUT.wasm OUTPUT.o"
  let obj ← IO.ofExcept (LeanExe.X86.Native.Object.compileChecked (← IO.FS.readBinFile src))
  IO.FS.writeBinFile dst obj
