import DirectX86.SumFile
import DirectX86.StaticLayout

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 6000000

namespace LeanExe.X86.StaticSum
open Link SumFile Demos.RunningSum

def elf : Disk :=
  ⟨file_nat% "build/x86/commands/sum-static", file_size% "build/x86/commands/sum-static"⟩

def installed := linkedImage objectFile elf

theorem preserved_parts : Preserved objectFile elf .code ∧ Preserved objectFile elf .info :=
  ⟨preserved (by decide +kernel), preserved (by decide +kernel)⟩

theorem artifacts : Artifacts (binary_file% "../../build/x86/commands/sum.wasm")
    Demos.RunningSum.module objectFile elf :=
  Link.artifacts input_file_decode preserved_parts (by decide +kernel)

theorem compiled : Native.compile Demos.RunningSum.module = .ok installed :=
  (artifacts.linkedImage_of_compile (by decide +kernel) exact_object).1

theorem interface : Command.Wired Demos.RunningSum.module objectFile elf startIndex :=
  Command.wired rfl rfl (by decide +kernel)

private theorem installed_size : installed.code.size = guestSize := by
  rw [installed, artifacts.linkedImage_eq image_entries_eq, Disk.text_size]
  decide +kernel

private theorem installed_target : installed.entries[23]? = some startOffset := by
  rw [installed, artifacts.linkedImage_eq image_entries_eq]
  decide +kernel

private theorem installed_text : ∃ off, elf.mapped guest installed.code.size 5 = some off ∧
    installed.code.data.toList = elf.bytes off installed.code.size := by
  obtain ⟨pos, _, _, here, _, same, _⟩ :=
    (artifacts.linkedImage_of_compile (by decide +kernel) exact_object).2
  have loc : locate objectFile elf .code = some 0x1140 := by decide +kernel
  have eq := Option.some.inj (here.symm.trans loc)
  subst pos
  rw [installed_size]
  refine ⟨0x1140, by decide +kernel, ?_⟩
  rw [installed, show (guestSize : Nat) = objectFile.length 1 by decide +kernel]
  exact same

theorem file_layout : Layout elf installed := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, installed_text, installed_size, installed_target⟩
  all_goals decide +kernel

#print axioms compiled
#print axioms interface
#print axioms file_layout

end LeanExe.X86.StaticSum
