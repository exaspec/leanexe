import DirectX86.NullCertificate
import DirectX86.LoopFiles

/-! Prove loop execution with arbitrary masks and null child pointers. -/

namespace LeanExe.X86

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 6000000

namespace CopyFile

theorem nullLoop : Loop.NullCertificate (binary_file% "../../build/x86/commands/copy.wasm")
    Verified.Examples.WasiReadAll.command.module objectFile executable
    Slots.childStart (Slot.offset Slots.candidates 49-34) :=
  Loop.verify_null verifiedLoop rfl rfl (by decide +kernel)

#print axioms nullLoop

end CopyFile

namespace SumFile

theorem nullLoop : Loop.NullCertificate (binary_file% "../../build/x86/commands/sum.wasm")
    Demos.RunningSum.module objectFile executable
    Slots.childStart (Slot.offset Slots.candidates 49-34) :=
  Loop.verify_null verifiedLoop rfl rfl (by decide +kernel)

#print axioms nullLoop

end SumFile

namespace SumFpFile

theorem nullLoop : Loop.NullCertificate (binary_file% "../../build/x86/commands/sumfp.wasm")
    Demos.RunningSumFp.module objectFile executable
    Slots.childStart (Slot.offset Slots.candidates 49-34) :=
  Loop.verify_null verifiedLoop rfl rfl (by decide +kernel)

#print axioms nullLoop

end SumFpFile

end LeanExe.X86
