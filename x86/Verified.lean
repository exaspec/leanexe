import DirectX86.Verified

def main (args : List String) : IO Unit := do
  let [src, dst] := args | throw <| IO.userError "usage: Verified.lean INPUT.wasm OUTPUT.o"
  let obj ← IO.ofExcept (LeanExe.X86.Native.Object.compileVerified (← IO.FS.readBinFile src))
  IO.FS.writeBinFile dst obj
