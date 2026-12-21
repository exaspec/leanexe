import DirectX86.StaticLoader
import DirectX86.StaticLaunch
import DirectX86.StaticDepth
import DirectX86.CycleRun
import DirectX86.StaticRules
import DirectX86.LinkedBodies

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

theorem installed_execution (copy : Sim.CompactInputs sum) (out : Sim.MultipleResults sum) :
    Implements sum installed :=
  Sim.linked artifacts (by decide +kernel) command.validity exact_object (bodies copy out installed)

theorem program_of_frames (copy : Sim.CompactInputs sum) (out : Sim.MultipleResults sum)
    {sys : System}
    {input : List UInt8} {rank : Log → Nat} (os : Reliable sys input rank)
    (bounds : InputBounds (input.map UInt8.toUInt64))
    {L D : Nat} (limits : InputLimits L D (input.map UInt8.toUInt64))
    (room : 4104 + limitMemory L D ≤ 65536 * 65535)
    {X : Setting} {top : Nat} {x : Machine} (launch : Launch elf X top x)
    (clean : x.v.trace = []) :
    ∃ values status, InputValues (input.map UInt8.toUInt64) values status ∧
      Executes X sys (stdout values) status.toUInt32.toBitVec .user x := by
  obtain ⟨values, status, parsed, ends⟩ := source os bounds limits room
  exact ⟨values, status, parsed,
    (launch.result file_layout clean (installed_execution copy out) (file_budget sys) parsed ends).cycles⟩

open _root_.X86.User in
theorem linux_of_frames (copy : Sim.CompactInputs sum) (out : Sim.MultipleResults sum)
    {sys : System} {input : List UInt8} {rank : Log → Nat} (os : Reliable sys input rank)
    (bounds : InputBounds (input.map UInt8.toUInt64))
    {L D : Nat} (limits : InputLimits L D (input.map UInt8.toUInt64))
    (room : 4104 + limitMemory L D ≤ 65536 * 65535)
    (choices : Linux.LoaderChoices) (pid : Linux.isTaskId choices.pid = true) :
    ∃ s u values status, Linux.load zen.boot elf.asFile invocation choices = some s ∧
      s.threads.get 0 = .ready u ∧ InputValues (input.map UInt8.toUInt64) values status ∧
      Executes (elf.setting zen s small) sys (stdout values) status.toUInt32.toBitVec
        .user (initialMachine s u) := by
  obtain ⟨s,u,found,ready⟩ := startup choices pid
  have launch := Launch.of_started file_layout ready (by rw [stack_bytes]; decide)
    zen_config.2.1 zen_config.2.2
  obtain ⟨values,status,read,run⟩ := program_of_frames copy out os bounds limits room launch rfl
  exact ⟨s,u,values,status,found,ready.ready,read,run⟩

#print axioms linux_of_frames
#print axioms installed_execution
#print axioms program_of_frames

end LeanExe.X86.StaticSum
