import Verified.Examples.WasiReadAllMessage
import DirectX86.CommandProof
import DirectX86.ObjectFile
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

def objectFile : Disk :=
  ⟨file_nat% "build/x86/commands/copy.o", file_size% "build/x86/commands/copy.o"⟩

def executable : Disk :=
  ⟨file_nat% "build/x86/commands/copy", file_size% "build/x86/commands/copy"⟩

theorem linked : Preserved objectFile executable .code ∧ Preserved objectFile executable .info :=
  ⟨preserved (by decide +kernel), preserved (by decide +kernel)⟩

#print axioms linked

theorem files : Artifacts (binary_file% "../../build/x86/commands/copy.wasm")
    command.module objectFile executable :=
  artifacts input_file_decode linked (by decide +kernel)

#print axioms files

theorem wired : Command.Wired command.module objectFile executable
    (Wrappers.effectIndex command.pure.module 2) :=
  Command.wired rfl rfl (by decide +kernel)

#print axioms wired

theorem dispatch : Command.Dispatches objectFile executable
    (Wrappers.effectIndex command.pure.module 2) :=
  wired.dispatch

#print axioms dispatch

end LeanExe.X86.CopyFile
