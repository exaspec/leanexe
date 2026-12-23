import DirectX86.RefCertificate
import DirectX86.StoreFiles

/-! Run each compiled field scan on scalar, null and live fields. -/

namespace LeanExe.X86

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 6000000

namespace CopyFile

theorem fieldScan : Loop.ScanCertificate (binary_file% "../../build/x86/commands/copy.wasm")
    Verified.Examples.WasiReadAll.command.module objectFile executable
    Slots.childStart (Slot.offset Slots.candidates 49-34) :=
  Loop.certify_scan pendingStore rfl rfl (by decide +kernel) (by decide +kernel)

#print axioms fieldScan

end CopyFile

namespace SumFile

theorem fieldScan : Loop.ScanCertificate (binary_file% "../../build/x86/commands/sum.wasm")
    Demos.RunningSum.module objectFile executable
    Slots.childStart (Slot.offset Slots.candidates 49-34) :=
  Loop.certify_scan pendingStore rfl rfl (by decide +kernel) (by decide +kernel)

#print axioms fieldScan

end SumFile

namespace SumFpFile

theorem fieldScan : Loop.ScanCertificate (binary_file% "../../build/x86/commands/sumfp.wasm")
    Demos.RunningSumFp.module objectFile executable
    Slots.childStart (Slot.offset Slots.candidates 49-34) :=
  Loop.certify_scan pendingStore rfl rfl (by decide +kernel) (by decide +kernel)

#print axioms fieldScan

end SumFpFile

end LeanExe.X86
