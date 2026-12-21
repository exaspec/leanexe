import DirectX86.StaticFile
import DirectX86.ElfHost

open X86 X86.User

namespace LeanExe.X86.StaticSum
open Link

set_option maxRecDepth 30000
set_option maxHeartbeats 3000000

theorem parsed : elf.accepted = true := by decide +kernel

theorem small : 9 * elf.size + 2^22 < 0x555555554000 := by decide +kernel

def invocation : Linux.Launch :=
  commandLine ("sum-static".toUTF8.data.toList.map UInt8.toBitVec)

theorem stack_bytes : invocation.stackBytes = 126686 := by decide +kernel

theorem startup (choices : Linux.LoaderChoices) (pid : Linux.isTaskId choices.pid = true) :
    ∃ s u, Linux.load zen.boot elf.asFile invocation choices = some s ∧
      Started elf invocation.stackBytes (elf.setting zen s small) s u :=
  Disk.boot parsed small (by decide +kernel) zen_config.1.settings pid
    (by rw [stack_bytes]; decide) (Nat.le_refl _)

#print axioms parsed
#print axioms stack_bytes
#print axioms startup

end LeanExe.X86.StaticSum
