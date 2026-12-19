import DirectX86.CommandCall
import DirectX86.SumFile
import DirectX86.SumFpFile
import DirectX86.CopyFile

namespace LeanExe.X86

theorem SumFile.delivers : Command.Delivers Demos.RunningSum.module
    SumFile.objectFile SumFile.executable Demos.RunningSum.startIndex :=
  SumFile.wired.delivers

theorem SumFpFile.delivers : Command.Delivers Demos.RunningSumFp.module
    SumFpFile.objectFile SumFpFile.executable Demos.RunningSumFp.startIndex :=
  SumFpFile.wired.delivers

open Verified.Examples.WasiReadAll in
theorem CopyFile.delivers : Command.Delivers command.module CopyFile.objectFile
    CopyFile.executable (Verified.Wasi.Wrappers.effectIndex command.pure.module 2) :=
  CopyFile.wired.delivers

#print axioms SumFile.delivers
#print axioms SumFpFile.delivers
#print axioms CopyFile.delivers

end LeanExe.X86
