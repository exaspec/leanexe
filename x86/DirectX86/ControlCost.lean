module

public import DirectX86.EnterControl

@[expose] public section

namespace LeanExe.X86.Native.Interval
open Wasm Wasm.SmallStep Slot Typed

set_option maxRecDepth 12000

noncomputable def work (prog : Program) (controls : List ControlFrame) :=
  sizeOf prog + (controls.map (fun frame => sizeOf frame.continuation + 1)).sum

variable {v : View} {m : Module} {im : Image} {ws us : Words}
  {k n i q p base stop ret : Nat} {s t saved expected rest carried : Stack}
  {values below : List Value} {targets : List Target} {controls : List ControlFrame}
  {prog code : Program} {target : Target}
variable {pa ra : Nat} {ps rs : Stack} {yes no : Program}

theorem work.pop {c : ControlFrame} : work c.continuation controls < work [] (c::controls) := by
  simp only [work,List.map_cons,List.sum_cons]
  omega

theorem work.next (op : Instruction) : work prog controls < work (op::prog) controls := by
  simp only [work, List.cons.sizeOf_spec]
  omega

theorem work.block :
    work code (⟨.block,pa,ra,code,prog,values.drop pa⟩::controls) <
      work (.block pa ra code ps rs::prog) controls := by
  simp only [work, List.cons.sizeOf_spec, List.map_cons, List.sum_cons, Instruction.block.sizeOf_spec]
  omega

theorem work.loop :
    work code (⟨.loop,pa,ra,code,prog,values.drop pa⟩::controls) <
      work (.loop pa ra code ps rs::prog) controls := by
  simp only [work, List.cons.sizeOf_spec, List.map_cons, List.sum_cons, Instruction.loop.sizeOf_spec]
  omega

#print axioms work.block
#print axioms work.loop

end LeanExe.X86.Native.Interval
