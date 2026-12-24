module

public import Verified.Examples.Literals
public import Verified.Memory.Pack

@[expose] public section

/-! A proof witness for the packed Wasm output. The optimizer has no
dependency on this module. Check the emitted bytes against this witness
in the file test. -/

namespace Verified.Examples.MemoryLoop

open LeanExe LeanExe.Pipeline

def loop (count : UInt64) : UInt64 :=
  LeanExe.loop count 0 fun index acc =>
    acc + (((0xff0041 : UInt64) >>> ((index % 3) * 8)) &&& 255)

theorem read_mod (i : UInt64) :
    (bytes![65, 0, 255]).get (i % 3) =
      (((0xff0041 : UInt64) >>> ((i % 3) * 8)) &&& 255) := by
  have h : (i % 3).toNat < 3 := by
    rw [UInt64.toNat_mod]
    exact Nat.mod_lt _ (by decide)
  have cases3 : i % 3 = 0 ∨ i % 3 = 1 ∨ i % 3 = 2 := by omega
  rcases cases3 with h0 | h1 | h2
  · rw [h0]; decide +kernel
  · rw [h1]; decide +kernel
  · rw [h2]; decide +kernel

theorem loop_eq : loop = Literals.loop := by
  funext count
  simp only [loop, Literals.loop, read_mod]

verified_compile compiled := [loop]

set_option maxRecDepth 8192 in
noncomputable def selected : Memory.Leaf compiled.module 2 :=
  ⟨compiled.code_2, rfl, compiled.code_eq_2, Memory.of_inspect (by decide +kernel)⟩

theorem implements :
    ImplementsPureA false (selected.output "loop") 0 Literals.loop := by
  rw [← loop_eq]
  exact selected.implements "loop" compiled.loop.pure

end Verified.Examples.MemoryLoop
