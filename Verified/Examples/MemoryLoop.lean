module

public import Verified.Examples.Literals
public import Verified.Memory.Close

@[expose] public section

/-! A source-backed replacement for the allocating loop in the literal example.
The loop and the 64-bit additions are unchanged. Its three possible loads
become word constants before the closed-function check. -/

namespace Verified.Examples.MemoryLoop

open LeanExe.Pipeline

def loop (count : UInt64) : UInt64 :=
  LeanExe.loop count 0 fun index acc =>
    let r := index % 3
    acc + (if r = 0 then 65 else if r = 1 then 0 else 255)

theorem read_mod (i : UInt64) :
    (bytes![65, 0, 255]).get (i % 3) =
      (if i % 3 = 0 then 65 else if i % 3 = 1 then 0 else 255) := by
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
