import LeanExe.Optimization.Profile

namespace IntegerCallTests

open Wasm LeanExe.Optimization IntegerCalls

private def loop (body : Program) : Program := [.loop 0 0 body]
private def edit (m : Module) (body : Program) := (IntegerCalls.edit m body).val
private def call (id dst : Nat) : Program := [.localGet 4, .call id, .localSet dst]

private def leaf : Module := {funcs := [direct 17 3 [] none]}

example : edit leaf (call 0 5) = call 0 5 := by rfl
example : edit leaf (loop (call 0 5)) =
    loop [.localGet 4, Specialize.one [.constI64 17], .mulI64, .constI64 3, .addI64, .localSet 5] := by rfl

private def chain (callee : Wasm.Function) (id : Nat) : Module :=
  { imports := [⟨"env", "other", [.i64, .i64, .i64], [.i64]⟩]
    funcs := [callee, wrapper 13 29 id [] none] }

private def nested := loop [.block 0 0 (call 2 4)]
private def base := affine [] none

example : edit (chain base 1) nested =
    loop [.block 0 0 [.localGet 4, Specialize.one [Specialize.one [.constI64 13]],
      .mulI64, .constI64 29, .addI64, .localSet 4]] := by rfl
example : edit (chain base 0) nested = nested := by rfl
example : edit (chain {base with body := base.body ++ [.unreachable]} 1) nested = nested := by rfl
example : edit (chain {base with params := [.i64, .i64]} 1) nested = nested := by rfl

private def shift : Module := {funcs := [shifted 0 64 127 [] none]}

example : edit shift (loop (call 0 4)) = loop (shiftedAt 0 64 127 4 []) := by rfl
example : edit shift (loop (call 0 5)) = loop (call 0 5) := by rfl

example : Level.runtime.fixed = some .runtime := by rfl
example : Level.alternatives.contains .runtime = false := by rfl

#print axioms IntegerCalls.inlineDirect
#print axioms IntegerCalls.inlineWrapper
#print axioms IntegerCalls.inlineShifted
#print axioms Recipe.correct
#print axioms Level.fileSound

end IntegerCallTests
