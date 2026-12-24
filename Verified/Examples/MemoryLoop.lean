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

theorem loop_eq : loop = Literals.loop :=
  Memory.Pack.loop_eq [65, 0, 255] (by decide) (by decide)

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
