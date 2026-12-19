import DirectX86.RecordAddress
import DirectX86.RecordFiles

/-! Use the source branch already identified in the release helper.
Check the linked copies and the slot increment at their actual offsets. -/

namespace LeanExe.X86

set_option maxRecDepth 100000
set_option maxHeartbeats 6000000

namespace CopyFile

theorem loadAddress : Slot.Address32 Verified.Examples.WasiReadAll.command.module
    objectFile executable Slots.childStart :=
  childSegment.address (by decide +kernel)

#print axioms loadAddress

theorem loopUpdates : Slot.LocalUpdates Verified.Examples.WasiReadAll.command.module
    objectFile executable (Slots.childStart+178) (Slot.offset Slots.candidates 49-34) :=
  childSegment.updates rfl (by decide +kernel)

#print axioms loopUpdates

end CopyFile

namespace SumFile

theorem loadAddress : Slot.Address32 Demos.RunningSum.module
    objectFile executable Slots.childStart :=
  childSegment.address (by decide +kernel)

#print axioms loadAddress

theorem loopUpdates : Slot.LocalUpdates Demos.RunningSum.module objectFile executable
    (Slots.childStart+178) (Slot.offset Slots.candidates 49-34) :=
  childSegment.updates rfl (by decide +kernel)

#print axioms loopUpdates

end SumFile

namespace SumFpFile

theorem loadAddress : Slot.Address32 Demos.RunningSumFp.module
    objectFile executable Slots.childStart :=
  childSegment.address (by decide +kernel)

#print axioms loadAddress

theorem loopUpdates : Slot.LocalUpdates Demos.RunningSumFp.module objectFile executable
    (Slots.childStart+178) (Slot.offset Slots.candidates 49-34) :=
  childSegment.updates rfl (by decide +kernel)

#print axioms loopUpdates

end SumFpFile

end LeanExe.X86
