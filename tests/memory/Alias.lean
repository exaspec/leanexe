import LeanExe.Optimization.Advanced

/-! Kernel checks for recognition and conservative rejection. -/

namespace AliasTests

open Wasm LeanExe.Optimization

private def m (n : UInt64) : Module := {funcs := [Alias.bucket n [] none]}
private def malformed : Module :=
  {funcs := [{Alias.bucket 10 [] none with body := Alias.increment 10 ++ [.store64 0]}]}
private def imported : Module :=
  {m 10 with imports := [⟨"env", "unknown", [.i64,.i64], [.i64]⟩]}

example : (Alias.infer (m 10) 0).map Subtype.val = some 10 := by rfl
example : Alias.infer (m 0) 0 = none := by rfl
example : Alias.infer (m 536870911) 0 = none := by rfl
example : Alias.infer malformed 0 = none := by rfl
example : Alias.infer imported 0 = none := by rfl
example : Alias.infer imported 2 = none := by rfl
example : (Alias.infer imported 1).map Subtype.val = some 10 := by rfl

private def call : Program := [.localGet 3, .localGet 4, .call 0, .localSet 3]
private def effect := Alias.effect (m 10) 0 1 3
example : (effect (call ++ [.br 0])).isSome = true := by rfl
example : effect (call ++ [.localSet 3, .br 0]) = none := by rfl
example : effect (call ++ [.store64 0, .br 0]) = none := by rfl
example : effect (call ++ [.iff 0 0 [.localSet 1] [], .br 0]) = none := by rfl
example : effect [.localGet 0, .localGet 4, .call 0, .localSet 3] = none := by rfl

private def load : Program := [.localGet 0, .wrapI64, .load64 0]
private def saved : Program := load ++ [.localSet 1]
private def reuse (p : Program) := (Reuse.edit (m 10) p).val
example : reuse (saved ++ load) = saved ++ [.localGet 1] := by rfl
private def stop (op : Instruction) := saved ++ [op] ++ load
example : reuse (stop (.localTee 0)) = stop (.localTee 0) := by rfl
example : reuse (stop (.localSet 1)) = stop (.localSet 1) := by rfl
example : reuse (stop (.call 0)) = stop (.call 0) := by rfl
example : reuse (stop (.store64 0)) = stop (.store64 0) := by rfl

private def join (k : UInt64) := Reuse.adjacent 3 12 32 48 (Reuse.reloadSize 3 k 48 []) [] []
example : (Reuse.coalescing (m 10) (join 32)).val =
    Reuse.adjacent 3 12 32 48 (Reuse.distance 3 12 32 []) [] [] := by rfl
example : (Reuse.coalescing (m 10) (join 31)).val = join 31 := by rfl

#print axioms Alias.apart
#print axioms Alias.bucket_summary
#print axioms Alias.update
#print axioms Alias.guardLoop
#print axioms Reuse.forward
#print axioms Reuse.coalesce
#print axioms aliases_sound
#print axioms aliases_file

end AliasTests
