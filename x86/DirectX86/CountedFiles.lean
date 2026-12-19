import DirectX86.CountedCertificate
import DirectX86.RefFiles

/-! Bind initialization, the block and the compiler continuation to the files. -/

namespace LeanExe.X86

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 6000000

namespace CopyFile

theorem recordScan : Loop.CountedCertificate (binary_file% "../../build/x86/commands/copy.wasm")
    Verified.Examples.WasiReadAll.command.module objectFile executable
    Slots.childStart (Slot.offset Slots.candidates 49-34) :=
  Loop.certify_counted fieldScan rfl (by decide +kernel)

#print axioms recordScan

end CopyFile

namespace SumFile

theorem recordScan : Loop.CountedCertificate (binary_file% "../../build/x86/commands/sum.wasm")
    Demos.RunningSum.module objectFile executable
    Slots.childStart (Slot.offset Slots.candidates 49-34) :=
  Loop.certify_counted fieldScan rfl (by decide +kernel)

#print axioms recordScan

end SumFile

namespace SumFpFile

theorem recordScan : Loop.CountedCertificate (binary_file% "../../build/x86/commands/sumfp.wasm")
    Demos.RunningSumFp.module objectFile executable
    Slots.childStart (Slot.offset Slots.candidates 49-34) :=
  Loop.certify_counted fieldScan rfl (by decide +kernel)

#print axioms recordScan

end SumFpFile

end LeanExe.X86
