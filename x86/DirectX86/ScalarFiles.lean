import DirectX86.ScalarCertificate
import DirectX86.LoadFiles

/-! Execution of the linked 1,272-byte loop for scalar record fields. -/

namespace LeanExe.X86

set_option maxRecDepth 100000
set_option maxHeartbeats 6000000

namespace CopyFile

theorem scalarLoop : Loop.ScalarCertificate (binary_file% "../../build/x86/commands/copy.wasm")
    Verified.Examples.WasiReadAll.command.module objectFile executable
    Slots.childStart (Slot.offset Slots.candidates 49-34) :=
  Loop.scalar_certificate loopRule rfl (by decide +kernel)

#print axioms scalarLoop

end CopyFile

namespace SumFile

theorem scalarLoop : Loop.ScalarCertificate (binary_file% "../../build/x86/commands/sum.wasm")
    Demos.RunningSum.module objectFile executable
    Slots.childStart (Slot.offset Slots.candidates 49-34) :=
  Loop.scalar_certificate loopRule rfl (by decide +kernel)

#print axioms scalarLoop

end SumFile

namespace SumFpFile

theorem scalarLoop : Loop.ScalarCertificate (binary_file% "../../build/x86/commands/sumfp.wasm")
    Demos.RunningSumFp.module objectFile executable
    Slots.childStart (Slot.offset Slots.candidates 49-34) :=
  Loop.scalar_certificate loopRule rfl (by decide +kernel)

#print axioms scalarLoop

end SumFpFile

end LeanExe.X86
