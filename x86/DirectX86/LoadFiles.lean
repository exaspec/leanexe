import DirectX86.LoopCertificate
import DirectX86.LocalFiles

/-! Bind the load and its out-of-bounds handler to each linked command. -/

namespace LeanExe.X86

set_option maxRecDepth 100000
set_option maxHeartbeats 6000000

namespace CopyFile

theorem childRead : Slot.ChildRead (binary_file% "../../build/x86/commands/copy.wasm")
    Verified.Examples.WasiReadAll.command.module objectFile executable
    Slots.childStart (Slot.offset Slots.candidates 49-34) :=
  (childSegment.load rfl loadAddress loopUpdates (by decide +kernel)).read childSegment

#print axioms childRead

theorem loopEdges : Loop.RecordLoop (binary_file% "../../build/x86/commands/copy.wasm")
    Verified.Examples.WasiReadAll.command.module objectFile executable
    Slots.childStart (Slot.offset Slots.candidates 49-34) :=
  Loop.edges childRead rfl (by decide +kernel)

#print axioms loopEdges

theorem loopRule : Loop.Certificate (binary_file% "../../build/x86/commands/copy.wasm")
    Verified.Examples.WasiReadAll.command.module objectFile executable
    Slots.childStart (Slot.offset Slots.candidates 49-34) :=
  Loop.certify loopEdges childSegment rfl

#print axioms loopRule

end CopyFile

namespace SumFile

theorem childRead : Slot.ChildRead (binary_file% "../../build/x86/commands/sum.wasm")
    Demos.RunningSum.module objectFile executable
    Slots.childStart (Slot.offset Slots.candidates 49-34) :=
  (childSegment.load rfl loadAddress loopUpdates (by decide +kernel)).read childSegment

#print axioms childRead

theorem loopEdges : Loop.RecordLoop (binary_file% "../../build/x86/commands/sum.wasm")
    Demos.RunningSum.module objectFile executable
    Slots.childStart (Slot.offset Slots.candidates 49-34) :=
  Loop.edges childRead rfl (by decide +kernel)

#print axioms loopEdges

theorem loopRule : Loop.Certificate (binary_file% "../../build/x86/commands/sum.wasm")
    Demos.RunningSum.module objectFile executable
    Slots.childStart (Slot.offset Slots.candidates 49-34) :=
  Loop.certify loopEdges childSegment rfl

#print axioms loopRule

end SumFile

namespace SumFpFile

theorem childRead : Slot.ChildRead (binary_file% "../../build/x86/commands/sumfp.wasm")
    Demos.RunningSumFp.module objectFile executable
    Slots.childStart (Slot.offset Slots.candidates 49-34) :=
  (childSegment.load rfl loadAddress loopUpdates (by decide +kernel)).read childSegment

#print axioms childRead

theorem loopEdges : Loop.RecordLoop (binary_file% "../../build/x86/commands/sumfp.wasm")
    Demos.RunningSumFp.module objectFile executable
    Slots.childStart (Slot.offset Slots.candidates 49-34) :=
  Loop.edges childRead rfl (by decide +kernel)

#print axioms loopEdges

theorem loopRule : Loop.Certificate (binary_file% "../../build/x86/commands/sumfp.wasm")
    Demos.RunningSumFp.module objectFile executable
    Slots.childStart (Slot.offset Slots.candidates 49-34) :=
  Loop.certify loopEdges childSegment rfl

#print axioms loopRule

end SumFpFile

end LeanExe.X86
