import DirectX86.SlotPairFile

/-! Concrete stack arithmetic intervals in the three linked commands.
The counts prevent an empty or truncated list from passing silently. -/

namespace LeanExe.X86
open LeanExe.X86.Link

set_option maxHeartbeats 8000000
set_option maxRecDepth 100000
set_option exponentiation.threshold 8192

def arithmeticTable : Disk :=
  ⟨file_nat% "build/x86/commands/patterns.bin", file_size% "build/x86/commands/patterns.bin"⟩

-- Separate reductions bound the kernel's working set.
private theorem batch0 : Slot.Patterns arithmeticTable 0 45 :=
  Slot.patterns (by decide +kernel)

private theorem batch45 : Slot.Patterns arithmeticTable 45 45 :=
  Slot.patterns (by decide +kernel)

private theorem batch90 : Slot.Patterns arithmeticTable 90 45 :=
  Slot.patterns (by decide +kernel)

private theorem batch135 : Slot.Patterns arithmeticTable 135 45 :=
  Slot.patterns (by decide +kernel)

private theorem batch180 : Slot.Patterns arithmeticTable 180 45 :=
  Slot.patterns (by decide +kernel)

private theorem batch225 : Slot.Patterns arithmeticTable 225 36 :=
  Slot.patterns (by decide +kernel)

theorem checkedPatterns : Slot.Patterns arithmeticTable 0 (arithmeticTable.size / 32) :=
  ((((batch0.append batch45).append batch90).append batch135).append batch180).append batch225

#print axioms checkedPatterns

namespace CopyFile.Slots

def obj : Disk :=
  ⟨file_nat% "build/x86/commands/copy.o", file_size% "build/x86/commands/copy.o"⟩

def exe : Disk :=
  ⟨file_nat% "build/x86/commands/copy", file_size% "build/x86/commands/copy"⟩

def candidates : Disk :=
  ⟨file_nat% "build/x86/commands/copy.slots", file_size% "build/x86/commands/copy.slots"⟩

theorem arithmetic : Slot.Sites obj exe arithmeticTable candidates 100 :=
  Slot.sites checkedPatterns (by decide +kernel)

#print axioms arithmetic

def childStart := Slot.offset candidates 44 - 50

theorem composed : Slot.MultiplyAdd obj exe (childStart+50) 13 :=
  arithmetic.multiplyAdd 44 (by decide) (by decide +kernel) (by decide +kernel) rfl rfl

#print axioms composed

end CopyFile.Slots

namespace SumFile.Slots

def obj : Disk :=
  ⟨file_nat% "build/x86/commands/sum.o", file_size% "build/x86/commands/sum.o"⟩

def exe : Disk :=
  ⟨file_nat% "build/x86/commands/sum", file_size% "build/x86/commands/sum"⟩

def candidates : Disk :=
  ⟨file_nat% "build/x86/commands/sum.slots", file_size% "build/x86/commands/sum.slots"⟩

theorem arithmetic : Slot.Sites obj exe arithmeticTable candidates 391 :=
  Slot.sites checkedPatterns (by decide +kernel)

#print axioms arithmetic

def childStart := Slot.offset candidates 44 - 50

theorem composed : Slot.MultiplyAdd obj exe (childStart+50) 13 :=
  arithmetic.multiplyAdd 44 (by decide) (by decide +kernel) (by decide +kernel) rfl rfl

#print axioms composed

end SumFile.Slots

namespace SumFpFile.Slots

def obj : Disk :=
  ⟨file_nat% "build/x86/commands/sumfp.o", file_size% "build/x86/commands/sumfp.o"⟩

def exe : Disk :=
  ⟨file_nat% "build/x86/commands/sumfp", file_size% "build/x86/commands/sumfp"⟩

def candidates : Disk :=
  ⟨file_nat% "build/x86/commands/sumfp.slots", file_size% "build/x86/commands/sumfp.slots"⟩

theorem arithmetic : Slot.Sites obj exe arithmeticTable candidates 1192 :=
  Slot.sites checkedPatterns (by decide +kernel)

#print axioms arithmetic

def childStart := Slot.offset candidates 44 - 50

theorem composed : Slot.MultiplyAdd obj exe (childStart+50) 13 :=
  arithmetic.multiplyAdd 44 (by decide) (by decide +kernel) (by decide +kernel) rfl rfl

#print axioms composed

end SumFpFile.Slots

end LeanExe.X86
