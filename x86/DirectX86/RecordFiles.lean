import DirectX86.RecordSegment
import DirectX86.SlotFiles
import DirectX86.SumFile
import DirectX86.SumFpFile
import DirectX86.CopyFile

/-! Source and machine steps for the address of a record child in each
command's release helper. Both sides use the input files on disk. -/

namespace LeanExe.X86

set_option maxRecDepth 100000
set_option maxHeartbeats 6000000

namespace CopyFile

theorem childAddress : Slot.Child (binary_file% "../../build/x86/commands/copy.wasm")
    Verified.Examples.WasiReadAll.command.module objectFile executable Slots.childStart :=
  Slot.child files rfl rfl Slots.composed (by decide +kernel)

#print axioms childAddress

theorem compiledChild : Slot.LoweredChild (binary_file% "../../build/x86/commands/copy.wasm")
    Verified.Examples.WasiReadAll.command.module objectFile executable Slots.childStart :=
  Slot.lowered_child childAddress rfl (by decide +kernel)

#print axioms compiledChild

theorem childSegment : Slot.ChildSegment (binary_file% "../../build/x86/commands/copy.wasm")
    Verified.Examples.WasiReadAll.command.module objectFile executable Slots.childStart :=
  compiledChild.segment

#print axioms childSegment

end CopyFile

namespace SumFile

theorem childAddress : Slot.Child (binary_file% "../../build/x86/commands/sum.wasm")
    Demos.RunningSum.module objectFile executable Slots.childStart :=
  Slot.child files rfl rfl Slots.composed (by decide +kernel)

#print axioms childAddress

theorem compiledChild : Slot.LoweredChild (binary_file% "../../build/x86/commands/sum.wasm")
    Demos.RunningSum.module objectFile executable Slots.childStart :=
  Slot.lowered_child childAddress rfl (by decide +kernel)

#print axioms compiledChild

theorem childSegment : Slot.ChildSegment (binary_file% "../../build/x86/commands/sum.wasm")
    Demos.RunningSum.module objectFile executable Slots.childStart :=
  compiledChild.segment

#print axioms childSegment

end SumFile

namespace SumFpFile

theorem childAddress : Slot.Child (binary_file% "../../build/x86/commands/sumfp.wasm")
    Demos.RunningSumFp.module objectFile executable Slots.childStart :=
  Slot.child files rfl rfl Slots.composed (by decide +kernel)

#print axioms childAddress

theorem compiledChild : Slot.LoweredChild (binary_file% "../../build/x86/commands/sumfp.wasm")
    Demos.RunningSumFp.module objectFile executable Slots.childStart :=
  Slot.lowered_child childAddress rfl (by decide +kernel)

#print axioms compiledChild

theorem childSegment : Slot.ChildSegment (binary_file% "../../build/x86/commands/sumfp.wasm")
    Demos.RunningSumFp.module objectFile executable Slots.childStart :=
  compiledChild.segment

#print axioms childSegment

end SumFpFile

end LeanExe.X86
