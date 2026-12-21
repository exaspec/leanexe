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
    [⟨0x10c43, 0, 3⟩, ⟨0x11105, 1, 7⟩, ⟨0x115c7, 1, 7⟩, ⟨0x17c4a, 2, 60⟩] :=
  SumFile.delivers.calls (by decide +kernel)

theorem SumFpFile.calls : Command.Calls Demos.RunningSumFp.module
    SumFpFile.objectFile SumFpFile.executable Demos.RunningSumFp.startIndex
    [⟨0x32490, 0, 3⟩, ⟨0x32952, 1, 7⟩, ⟨0x32e14, 1, 7⟩, ⟨0x3880b, 2, 57⟩] :=
  SumFpFile.delivers.calls (by decide +kernel)

open Verified.Examples.WasiReadAll in
theorem CopyFile.calls : Command.Calls command.module CopyFile.objectFile CopyFile.executable
    (Verified.Wasi.Wrappers.effectIndex command.pure.module 2)
    [⟨0x3857, 0, 3⟩, ⟨0x3d19, 1, 7⟩, ⟨0x41db, 1, 7⟩, ⟨0x4cf6, 2, 42⟩,
     ⟨0x5419, 0, 33⟩, ⟨0x5a9c, 2, 0⟩] :=
  CopyFile.delivers.calls (by decide +kernel)

#print axioms CopyFile.calls
#print axioms SumFile.calls
#print axioms SumFpFile.calls

end LeanExe.X86
