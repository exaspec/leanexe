import TestSupport.RegisterLoop.A64
import TestSupport.RegisterLoop.ArmCompiled
import LeanExe.Pipeline.FileBytes
import LeanExe.Elf64

namespace RegisterLoop
open LeanExe.Elf64

set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

def raw := binary_file% "../../../build/registers/register.bin"
def ordinary := binary_file% "../../../build/registers/compiled.bin"

theorem register : Arm.Executes raw := Arm.verify (by decide +kernel)

theorem baseline : ArmCompiled.Executes ordinary := ArmCompiled.verify (by decide +kernel)

def exe : Disk :=
  ⟨file_nat% "build/registers/run", file_size% "build/registers/run"⟩

def address := (exe.symbol "register_loop" 0x12 20).getD 0
def position := (exe.mapped address 20 5).getD 0
def textAddress := (exe.symbol "compiled_text" 0x12 260).getD 0
def textPosition := (exe.mapped textAddress 260 5).getD 0

theorem registerAt : FunctionAt exe 183 "register_loop" address position 20 raw := by
  apply functionAt <;> decide +kernel

theorem compiledAt : FunctionAt exe 183 "compiled_text" textAddress textPosition 260 ordinary := by
  apply functionAt <;> decide +kernel

theorem linked :
    Arm.Executes (exe.bytes position 20).toByteArray ∧
    ArmCompiled.Executes (exe.bytes textPosition 260).toByteArray :=
  ⟨registerAt.transfer register, compiledAt.transfer baseline⟩

#print axioms registerAt
#print axioms compiledAt
#print axioms linked
#print axioms register
#print axioms baseline

end RegisterLoop
