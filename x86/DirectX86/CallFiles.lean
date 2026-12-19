import DirectX86.CommandSites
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

set_option maxRecDepth 100000
set_option maxHeartbeats 6000000

-- (setup offset relative to lx_code, import number, first vector slot).
theorem SumFile.calls : Command.Calls Demos.RunningSum.module
    SumFile.objectFile SumFile.executable Demos.RunningSum.startIndex
    [⟨0x10829, 0, 3⟩, ⟨0x10cc5, 1, 7⟩, ⟨0x11161, 1, 7⟩, ⟨0x17735, 2, 60⟩] :=
  SumFile.delivers.calls (by decide +kernel)

theorem SumFpFile.calls : Command.Calls Demos.RunningSumFp.module
    SumFpFile.objectFile SumFpFile.executable Demos.RunningSumFp.startIndex
    [⟨0x2d9d2, 0, 3⟩, ⟨0x2de6e, 1, 7⟩, ⟨0x2e30a, 1, 7⟩, ⟨0x33c52, 2, 57⟩] :=
  SumFpFile.delivers.calls (by decide +kernel)

open Verified.Examples.WasiReadAll in
theorem CopyFile.calls : Command.Calls command.module CopyFile.objectFile CopyFile.executable
    (Verified.Wasi.Wrappers.effectIndex command.pure.module 2)
    [⟨0x37c3, 0, 3⟩, ⟨0x3c5f, 1, 7⟩, ⟨0x40fb, 1, 7⟩, ⟨0x4937, 2, 42⟩,
     ⟨0x4e20, 0, 33⟩, ⟨0x54a3, 2, 0⟩] :=
  CopyFile.delivers.calls (by decide +kernel)

#print axioms CopyFile.calls
#print axioms SumFile.calls
#print axioms SumFpFile.calls

end LeanExe.X86
