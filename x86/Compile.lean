import DirectX86.Object

def main (args : List String) : IO Unit := do
  let [src, dst] := args | throw <| IO.userError "usage: Compile.lean INPUT.wasm OUTPUT.o"
  let obj ← IO.ofExcept (LeanExe.X86.Native.Object.compileObject (← IO.FS.readBinFile src))
  IO.FS.writeBinFile dst obj
