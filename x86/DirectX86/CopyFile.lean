import Verified.Examples.WasiReadAllSteady
import DirectX86.CommandStart
import DirectX86.CopyImage
import LeanExe.Pipeline.FileBytes

namespace LeanExe.X86.CopyFile
open LeanExe.X86.Link

set_option maxRecDepth 100000
set_option maxHeartbeats 6000000

file_theorems input Verified.Examples.WasiReadAll.command "../../build/x86/commands/copy.wasm" from Verified.Examples.WasiReadAll.command.bytes

open Wasm LeanExe LeanExe.Wasi LeanExe.Pipeline Verified.Wasi Verified.Shim
open Verified.Examples.WasiReadAll

/-- The modeled Linux events for the exact Wasm input. Successful reads
and writes that advance give the copy result and its specified exit code. -/
theorem wasm_copy (F : OpenFlags) (L : ShimLayout) (I : Launch) (replies : Linux.Replies)
    {budget : Nat} (room : 4096 + budget ≤ 65536 * 65535)
    (bounded : Resource.CallPrefixBound (observedHost (linuxHost F L I replies))
      (.ofProg command.pure.program command.pure.funs) command.program
      .here 0 .nil linuxStart budget) :
    ∃ m, Encoding.decode (binary_file% "../../build/x86/commands/copy.wasm") = .ok m ∧
      ∃ bound, ∀ fuel ≥ bound, ∃ final message,
        run fuel m (Wrappers.effectIndex command.pure.module 2) linuxInitial []
            (linuxEnv F L I replies []) = .Trap final message ∧
          (ReadsSucceed final.host.world.events → WritesAdvance final.host.world.events →
            message = exitTrap ∧
              final.host.world.exited = some (statusOf (Linux.readData 0 final.host.world.events)) ∧
              Copies final.host.world.events) :=
  ⟨_, input_file_decode, linux_message F L I replies room bounded⟩

#print axioms wasm_copy

def executable : Disk :=
  ⟨file_nat% "build/x86/commands/copy", file_size% "build/x86/commands/copy"⟩

theorem linked : Preserved objectFile executable .code ∧ Preserved objectFile executable .info :=
  ⟨preserved (by decide +kernel), preserved (by decide +kernel)⟩

#print axioms linked

theorem files : Artifacts (binary_file% "../../build/x86/commands/copy.wasm")
    command.module objectFile executable :=
  artifacts input_file_decode linked (by decide +kernel)

#print axioms files

theorem exact_object : Native.Object.compileObject
    (binary_file% "../../build/x86/commands/copy.wasm") = .ok objectFile.contents :=
  (files.compile_iff (by decide +kernel)).mpr ⟨image_entries, image_entries_eq, image⟩

#print axioms exact_object

theorem wired : Command.Wired command.module objectFile executable
    (Wrappers.effectIndex command.pure.module 2) :=
  Command.wired rfl rfl (by decide +kernel)

#print axioms wired

theorem guest : Command.Guest command.module objectFile executable
    (Wrappers.effectIndex command.pure.module 2) :=
  ⟨Native.Object.Info.linked files (by decide +kernel) command.validity exact_object,
    wired, by decide +kernel⟩

#print axioms guest

theorem stack {src : ByteArray} {e : Disk} (a : Artifacts src command.module objectFile e) :
    Execution.Depth.Limit command.module (linkedImage objectFile e)
      (Wrappers.effectIndex command.pure.module 2) 880 := by
  rw [a.linkedImage_eq image_entries_eq]
  apply Execution.Depth.limit_of_check (d := 128)
  simp only [Execution.Depth.checkLimit, Execution.charge, Disk.text_word]
  decide +kernel

#print axioms stack

theorem guest_copy (F : OpenFlags) (L : ShimLayout) (I : Launch) (replies : Linux.Replies)
    {h : Execution.Host (Observed LinuxWorld)} (env : h.env = linuxEnv F L I replies [])
    {X : _root_.X86.Demo.Setting} {s : Execution.Site} {x : Execution.Machine}
    (call : Command.Invocation command.module objectFile executable 880 X s h linuxStart x) :
    ∃ final why rc, Command.Trapped command.module objectFile executable
      (Wrappers.effectIndex command.pure.module 2) 880 X s h linuxStart x final why rc ∧
      (ReadsSucceed final.host.world.events → WritesAdvance final.host.world.events →
        why = .host exitTrap ∧ rc = h.failure exitTrap ∧
        final.host.world.exited = some (statusOf (Linux.readData 0 final.host.world.events)) ∧
        Copies final.host.world.events) := by
  obtain ⟨fuel,result⟩ := linux_message F L I replies (by unfold budget; omega) budget_bounded
  obtain ⟨final,msg,run,summary⟩ := result fuel (Nat.le_refl _)
  rw [← env] at run
  obtain ⟨why,rc,message,hit,steps⟩ := guest.trap (stack files) call run
  refine ⟨final,why,rc,steps,?_⟩
  intro reads writes
  obtain ⟨exit,copy⟩ := summary reads writes
  obtain ⟨reason,code⟩ := Command.exit_reported (message.trans exit) hit
  exact ⟨reason,code,copy⟩

#print axioms guest_copy

theorem guest_steady (F : OpenFlags) (L : ShimLayout) (I : Launch) (replies : Linux.Replies)
    (steady : Steady F L I replies)
    {h : Execution.Host (Observed LinuxWorld)} (env : h.env = linuxEnv F L I replies [])
    {X : _root_.X86.Demo.Setting} {s : Execution.Site} {x : Execution.Machine}
    (call : Command.Invocation command.module objectFile executable 880 X s h linuxStart x) :
    ∃ final, Command.Trapped command.module objectFile executable
      (Wrappers.effectIndex command.pure.module 2) 880 X s h linuxStart x final
        (.host exitTrap) (h.failure exitTrap) ∧
      final.host.world.exited = some (statusOf (Linux.readData 0 final.host.world.events)) ∧
      Copies final.host.world.events := by
  obtain ⟨fuel,result⟩ := linux_steady F L I replies steady
  obtain ⟨final,run,copy⟩ := result fuel (Nat.le_refl _)
  rw [← env] at run
  exact ⟨final,guest.exit (stack files) call run,copy⟩

#print axioms guest_steady

theorem dispatch : Command.Dispatches objectFile executable
    (Wrappers.effectIndex command.pure.module 2) :=
  wired.dispatch

#print axioms dispatch

end LeanExe.X86.CopyFile
