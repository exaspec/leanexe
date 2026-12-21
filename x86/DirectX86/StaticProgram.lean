import DirectX86.StaticFile
import DirectX86.StaticDepth

namespace LeanExe.X86.StaticSum
open Demos.RunningSum Execution X86.Demo SumFile Link

set_option maxRecDepth 100000
set_option maxHeartbeats 6000000

theorem file_charges : Depth.costs sum installed charges = true := by
  rw [installed, artifacts.linkedImage_eq image_entries_eq]
  simp only [Depth.costs, charge, Disk.text_word]
  decide +kernel

theorem file_budget (sys : System) : Budgeted installed sys := budgeted file_charges sys

#print axioms file_budget

theorem installed_execution (compiler : Execution.CompilerCorrect) :
    Implements sum installed := by
  obtain ⟨im, _, compiledImage, _, _, _, behavior⟩ :=
    compiler _ _ _ command.validity input_file_decode exact_object
  have eq := Except.ok.inj (compiledImage.symm.trans compiled)
  subst im
  exact @behavior

theorem program_of_compiler (compiler : Execution.CompilerCorrect) {sys : System}
    {input : List UInt8} {rank : Log → Nat} (os : Reliable sys input rank)
    (bounds : InputBounds (input.map UInt8.toUInt64))
    {L D : Nat} (limits : InputLimits L D (input.map UInt8.toUInt64))
    (room : 4104 + limitMemory L D ≤ 65536 * 65535)
    {X : Setting} {top : Nat} {x : Machine} (launch : Launch elf X top x)
    (clean : x.v.trace = []) :
    ∃ values status, InputValues (input.map UInt8.toUInt64) values status ∧
      Process X sys (Finished X values status) x := by
  obtain ⟨values, status, parsed, ends⟩ := source os bounds limits room
  exact ⟨values, status, parsed,
    launch.result file_layout clean (installed_execution compiler) (file_budget sys) parsed ends⟩

#print axioms installed_execution
#print axioms program_of_compiler

end LeanExe.X86.StaticSum
