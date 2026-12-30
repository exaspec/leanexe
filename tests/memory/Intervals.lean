import LeanExe.Optimization.Advanced
import LeanExe.Optimization.IntegerLoops

/-! Distinguish proved optimizations from tempting but unsound variants.
These kernel reductions check the actual outputs of the recognizers. -/

namespace IntervalTests

open Wasm LeanExe.Optimization LeanExe.Optimization.Interval

private def guardAt (limit : UInt64) : Program :=
  [.constI64 limit, .geUI64, .iff 0 0 [.unreachable] []]

-- An arbitrary input reduced modulo 10 lies in [0,9]. Copy it through
-- two locals and compute 3*x+2 in [2,29]. The limit is exclusive.
private def arithmetic : Program :=
  [.localGet 0, .constI64 10, .remUI64, .localTee 1, .localSet 2,
   .localGet 2, .constI64 3, .mulI64, .constI64 2, .addI64]

example : (Interval.fold (arithmetic ++ guardAt 30)).val = arithmetic ++ [.drop] := by rfl
example : (Interval.fold (arithmetic ++ guardAt 29)).val = arithmetic ++ guardAt 29 := by rfl

private def emptyTest (i : Nat) : Program :=
  [.localGet i, .eqzI64, .iff 0 0 [.unreachable] []]

-- Do not assume that division by zero returns a useful value.
private def zeroDiv : Program := [.localGet 0, .constI64 0, .divUI64, .localSet 1]
example : (Interval.fold (zeroDiv ++ emptyTest 1)).val = zeroDiv ++ emptyTest 1 := by rfl

private def across : Program := arithmetic ++ [.constI64 2, .divUI64, .localSet 1, .call 9]
example : (Interval.fold (across ++ emptyTest 1)).val =
    across ++ [.block 0 0 []] := by rfl

private def overwritten := across ++ [.localGet 0, .localSet 1] ++ emptyTest 1
example : (Interval.fold overwritten).val = overwritten := by rfl

-- Conservative overflow, underflow and truncation boundaries.
example : plus (point 0xffffffffffffffff) (point 1) = top := by rfl
example : times (point 0x8000000000000000) (point 2) = top := by rfl
example : minus (point 0) (point 1) = top := by rfl
example : minus ⟨4,8⟩ ⟨1,3⟩ = ⟨1,7⟩ := by rfl
private def wrapTest (x : UInt64) : Program :=
  [.constI64 x, .localSet 1, .localGet 1, .wrapI64, .iff 0 0 [.nop] [.unreachable]]
example : (Interval.fold (wrapTest 0xffffffff)).val =
    [.constI64 0xffffffff, .localSet 1, .block 0 0 [.nop]] := by rfl
example : (Interval.fold (wrapTest 0x100000000)).val = wrapTest 0x100000000 := by rfl

private def masked (c : UInt64) : Program :=
  [.localGet 0, .constI64 c, .andI64, .constI64 0, .neI64]
example : (Interval.fold (masked 1)).val =
    [.localGet 0, .constI64 1, .andI64, .wrapI64] := by rfl
example : (Interval.fold (masked 2)).val = masked 2 := by rfl

-- A saved header, a counted loop and a repeated length read. Check
-- mutation after the read too, since it can affect the next iteration.
private def setup : Program :=
  [.localGet 0, .wrapI64, .load64 0, .localSet 1, .constI64 0, .localSet 2]
private def check : Program :=
  [.localGet 2, .localTee 3, .localGet 0, .wrapI64, .load64 0, .ltUI64, .extendUI32]
private def counted (body : Program) : Program := setup ++
  [.block 0 0 [.loop 0 0 (Bounds.header 2 1 (body ++ [.localSet 4, .br 0]))]]
private def helper (body : Program) : Module := {funcs := [{body}]}
private def edit (m : Module) (p : Program) := (ArrayRange.edit m p).val
private def source := counted (check ++ [.call 0])
private def target := counted [.localGet 2, .localSet 3, .constI64 1, .call 0]
private def store : Program := [.constI64 0, .wrapI64, .constI64 0, .store64 0]

example : edit (helper []) source = target := by rfl
example : edit (helper store) source = source := by rfl
example : edit (helper [.call 0]) source = source := by rfl
example : edit {funcs := [], imports := [⟨"env", "unknown", [], []⟩]} source = source := by rfl
example : edit {funcs := []} source = source := by rfl

private def mutate (i : Nat) := counted (check ++ [.constI64 0, .localSet i])
example : edit {funcs := []} (mutate 0) = mutate 0 := by rfl
example : edit {funcs := []} (mutate 1) = mutate 1 := by rfl
private def changed := counted ([.constI64 3, .localSet 2] ++ check)
example : edit {funcs := []} changed = changed := by rfl
private def nestedWrite := counted (check ++ [.constI64 0, .eqzI64, .iff 0 0 store []])
example : edit {funcs := []} nestedWrite = nestedWrite := by rfl

private def update (extra : Program) : Program :=
  [.wrapI64, .eqz, .iff 0 1
    [.localGet 4, .constI64 3, .mulI64]
    (extra ++ [.localGet 4, .constI64 1, .xorI64]) [] [.i64]]

private def foldLoop (extra : Program) := counted (check ++ update extra)
private def integers (p : Program) := (IntegerLoops.edit {funcs := []} p).val

example : edit {funcs := []} (foldLoop []) = foldLoop [] := by rfl
example : integers (foldLoop []) =
    counted ([.localGet 2, .localSet 3, .constI64 1] ++ update []) := by rfl
example : integers (foldLoop store) = foldLoop store := by rfl
example : integers (foldLoop [.constI64 0, .localSet 1]) =
    foldLoop [.constI64 0, .localSet 1] := by rfl

#print axioms IntegerLoops.edit
#print axioms Interval.combine
#print axioms ReadOnly.call
#print axioms ArrayRange.repeatLoop
#print axioms ranges_sound
#print axioms ranges_file
#print axioms transformed_correct

end IntervalTests
