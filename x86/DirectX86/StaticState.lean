module

public import DirectX86.ElfLoad
public import Demos.RunningSum.Proof

@[expose] public section

namespace LeanExe.X86.StaticSum
open Wasm Execution Verified.Wasi

set_option maxRecDepth 40000
set_option maxHeartbeats 3000000

abbrev sum := Demos.RunningSum.module
abbrev initial {α : Type} := @Demos.RunningSum.initialStore α

def initialMemory : Mem := (Mem.empty 16).writeBytes 4096 [48, 10]
def globalValues : List Value := [.i64 4104, .i64 0, .i64 0, .i64 0]

theorem start_index : Demos.RunningSum.startIndex = 23 := by decide +kernel

theorem start_signature : signature sum 23 = some ⟨[], []⟩ := by decide +kernel

theorem globals_length : sum.globals.length = 4 := by decide +kernel

theorem cap : capacity sum = 65535 := by decide +kernel

variable {α : Type} (z : Observed α)

theorem globals_eq : (initial z).globals.globals = globalValues := by
  change ((sum.initialStore : Store Unit).globals.globals) = _
  decide +kernel

theorem memory_eq : (initial z).mem = initialMemory := rfl

theorem shape : Shape sum (initial z) := by
  constructor
  · change ((sum.initialStore : Store Unit).globalIds.take sum.globals.length).Nodup
    decide +kernel
  · rw [globals_eq, show sum.globals.map (fun g => g.declaredType.getD .i32) =
      [.i64, .i64, .i64, .i64] by decide +kernel]
    exact ⟨trivial, trivial, trivial, trivial, trivial⟩
  · rw [memory_eq, cap]
    decide +kernel
  · intro _
    rw [cap]
    change (sum.initialStore : Store Unit).memoryCap sum 0 = _
    decide +kernel
  · rw [memory_eq]
    intro i past _
    change 65536 * 16 ≤ i at past
    change (if _ : 4096 ≤ i ∧ i < 4096 + [48, 10].length then _ else _) = _
    rw [dite_eq_right (by simp; omega)]
    rfl

#print axioms shape
#print axioms start_signature

end LeanExe.X86.StaticSum
