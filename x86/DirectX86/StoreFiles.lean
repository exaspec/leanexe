import DirectX86.StoreCertificate
import DirectX86.NullFiles

/-! Connect the pending-list store and its bounds handler to the three files. -/

namespace LeanExe.X86

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 6000000

namespace CopyFile

theorem pendingStore : Loop.StoreCertificate (binary_file% "../../build/x86/commands/copy.wasm")
    Verified.Examples.WasiReadAll.command.module objectFile executable
    Slots.childStart (Slot.offset Slots.candidates 49-34) :=
  Loop.certify_store nullLoop rfl rfl (by decide +kernel)

#print axioms pendingStore

end CopyFile

namespace SumFile

theorem pendingStore : Loop.StoreCertificate (binary_file% "../../build/x86/commands/sum.wasm")
    Demos.RunningSum.module objectFile executable
    Slots.childStart (Slot.offset Slots.candidates 49-34) :=
  Loop.certify_store nullLoop rfl rfl (by decide +kernel)

#print axioms pendingStore

end SumFile

namespace SumFpFile

theorem pendingStore : Loop.StoreCertificate (binary_file% "../../build/x86/commands/sumfp.wasm")
    Demos.RunningSumFp.module objectFile executable
    Slots.childStart (Slot.offset Slots.candidates 49-34) :=
  Loop.certify_store nullLoop rfl rfl (by decide +kernel)

#print axioms pendingStore

end SumFpFile

end LeanExe.X86
