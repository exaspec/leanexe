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
  have cases3 : i % 3 = 0 ∨ i % 3 = 1 ∨ i % 3 = 2 := by
    simp only [← UInt64.toNat_inj, UInt64.reduceToNat]
    omega
  rcases cases3 with h0 | h1 | h2
  · rw [h0]; decide +kernel
  · rw [h1]; decide +kernel
  · rw [h2]; decide +kernel

theorem loop_eq : loop = Literals.loop := by
  funext count
  simp only [loop, Literals.loop, read_mod]

verified_compile compiled := [loop]

set_option maxRecDepth 16384

private theorem checked {a b : Wasm.Function}
    (h : (Memory.matchFunction a b).isSome = true) : a = b :=
  ((Memory.matchFunction a b).get h).down

/-- Tie the rewrite pattern to the original program, including the call
indices, temporary slots, literal address and final release. -/
theorem original_shape :
    Literals.compiled.module.funcs[11]? = some (Memory.Pack.before 11 4096 [65, 0, 255]) := by
  rw [Literals.compiled.code_eq_11]
  exact congrArg some (checked (by decide +kernel))

/-- The proof witness must produce the same packed code as the rewrite. -/
theorem packed_shape :
    compiled.module.funcs[2]? = some (Memory.Pack.after 2 [65, 0, 255]) := by
  rw [compiled.code_eq_2]
  exact congrArg some (checked (by decide +kernel))

def selected : Memory.Leaf compiled.module 2 :=
  ⟨Memory.Pack.after 2 [65, 0, 255], rfl, packed_shape, Memory.of_inspect (by decide +kernel)⟩

theorem implements :
    ImplementsPureA false (selected.output "loop") 0 Literals.loop := by
  rw [← loop_eq]
  exact selected.implements "loop" compiled.loop.pure

end Verified.Examples.MemoryLoop
