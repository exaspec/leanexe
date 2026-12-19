import DirectX86.LoopCompile
import DirectX86.ScalarFiles

/-! Recompile the entire loop and recover its scalar execution theorem. -/

namespace LeanExe.X86

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 6000000

namespace CopyFile

theorem verifiedLoop : Loop.VerifiedLoop (binary_file% "../../build/x86/commands/copy.wasm")
    Verified.Examples.WasiReadAll.command.module objectFile executable
    Slots.childStart (Slot.offset Slots.candidates 49-34) :=
  Loop.verify_loop scalarLoop (by decide +kernel)

#print axioms verifiedLoop

end CopyFile

namespace SumFile

theorem verifiedLoop : Loop.VerifiedLoop (binary_file% "../../build/x86/commands/sum.wasm")
    Demos.RunningSum.module objectFile executable
    Slots.childStart (Slot.offset Slots.candidates 49-34) :=
  Loop.verify_loop scalarLoop (by decide +kernel)

#print axioms verifiedLoop

end SumFile

namespace SumFpFile

theorem verifiedLoop : Loop.VerifiedLoop (binary_file% "../../build/x86/commands/sumfp.wasm")
    Demos.RunningSumFp.module objectFile executable
    Slots.childStart (Slot.offset Slots.candidates 49-34) :=
  Loop.verify_loop scalarLoop (by decide +kernel)

#print axioms verifiedLoop

end SumFpFile

end LeanExe.X86
