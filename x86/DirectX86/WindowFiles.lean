import DirectX86.LinkedWindow

/-! The scanner proposes disjoint 24-byte intervals. Each certificate
checks a fixed count and reads the instructions from the final ELF. -/

namespace LeanExe.X86
open LeanExe.X86.Link

set_option maxRecDepth 100000
set_option maxHeartbeats 8000000
set_option exponentiation.threshold 8192

namespace SumFile.Calls

def obj : Disk :=
  ⟨file_nat% "build/x86/commands/sum.o", file_size% "build/x86/commands/sum.o"⟩

def exe : Disk :=
  ⟨file_nat% "build/x86/commands/sum", file_size% "build/x86/commands/sum"⟩

def rows : Disk :=
  ⟨file_nat% "build/x86/commands/sum.calls", file_size% "build/x86/commands/sum.calls"⟩

theorem checked : rows.size = 12*59 ∧ Windows obj exe rows 0 59 :=
  ⟨by decide +kernel, windows (by decide +kernel)⟩

#print axioms checked

end SumFile.Calls

namespace SumFpFile.Calls

def obj : Disk :=
  ⟨file_nat% "build/x86/commands/sumfp.o", file_size% "build/x86/commands/sumfp.o"⟩

def exe : Disk :=
  ⟨file_nat% "build/x86/commands/sumfp", file_size% "build/x86/commands/sumfp"⟩

def rows : Disk :=
  ⟨file_nat% "build/x86/commands/sumfp.calls", file_size% "build/x86/commands/sumfp.calls"⟩

private theorem batch0 : Windows obj exe rows 0 50 :=
  windows (by decide +kernel)

private theorem batch50 : Windows obj exe rows 50 50 :=
  windows (by decide +kernel)

private theorem batch100 : Windows obj exe rows 100 50 :=
  windows (by decide +kernel)

private theorem batch150 : Windows obj exe rows 150 50 :=
  windows (by decide +kernel)

private theorem batch200 : Windows obj exe rows 200 50 :=
  windows (by decide +kernel)

private theorem batch250 : Windows obj exe rows 250 50 :=
  windows (by decide +kernel)

private theorem batch300 : Windows obj exe rows 300 1 :=
  windows (by decide +kernel)

theorem checked : rows.size = 12*301 ∧ Windows obj exe rows 0 301 :=
  ⟨by decide +kernel,
    ((((((batch0.append batch50).append batch100).append batch150).append batch200).append batch250).append batch300)⟩

#print axioms checked

end SumFpFile.Calls

namespace CopyFile.Calls

def obj : Disk :=
  ⟨file_nat% "build/x86/commands/copy.o", file_size% "build/x86/commands/copy.o"⟩

def exe : Disk :=
  ⟨file_nat% "build/x86/commands/copy", file_size% "build/x86/commands/copy"⟩

def rows : Disk :=
  ⟨file_nat% "build/x86/commands/copy.calls", file_size% "build/x86/commands/copy.calls"⟩

theorem checked : rows.size = 12*12 ∧ Windows obj exe rows 0 12 :=
  ⟨by decide +kernel, windows (by decide +kernel)⟩

#print axioms checked

end CopyFile.Calls

end LeanExe.X86
