import LeanExe.Optimization.Advanced

/-! Check the selected instructions, independently of their semantic proofs. -/

namespace PeepholeTests

open LeanExe.Optimization Wasm

example : (simplify [.constI64 0xffffffffffffffff, .constI64 1, .addI64]).val =
    [.constI64 0] := by rfl

example : (simplify [.constI64 0, .constI64 1, .subI64]).val =
    [.constI64 0xffffffffffffffff] := by rfl

example : (simplify [.constI64 0x8000000000000000, .constI64 2, .mulI64]).val =
    [.constI64 0] := by rfl

example : (simplify [.constI64 0x100000003, .wrapI64]).val = [.const 3] := by rfl

example : (simplify [.constI64 1, .eqzI64, .br_if 0]).val = [.nop] := by rfl

example : (simplify [.const 2, .br_if 1, .unreachable]).val = [.br 1] := by rfl

example : (simplify [.loop 0 0 [.iff 0 0
    [.constI64 1, .eqzI64, .br_if 0, .localSet 3, .localGet 3]
    [.extendUI32, .constI64 0, .eqI64]]]).val =
    [.loop 0 0 [.iff 0 0 [.localTee 3] [.eqz]]] := by rfl

example : (simplify [.constI64 0x8000000000000000, .mulI64]).val =
    [.constI64 63, .shlI64] := by rfl

-- Do not change a non-power, confuse slots or fold a possibly trapping division.
example : (simplify [.constI64 0, .mulI64, .constI64 3, .mulI64]).val =
    [.constI64 0, .mulI64, .constI64 3, .mulI64] := by rfl

example : (simplify [.localSet 3, .localGet 4, .constI64 1, .eqI64]).val =
    [.localSet 3, .localGet 4, .constI64 1, .eqI64] := by rfl

example : (simplify [.constI64 1, .constI64 0, .divUI64]).val =
    [.constI64 1, .constI64 0, .divUI64] := by rfl

example : (walk Shorten.locals 0 [.block 0 0 [.localSet 0, .localGet 0]]).val =
    [.block 0 0 [.localSet 0, .localGet 0]] := by rfl

-- Even unreachable unsupported instructions must fail the input check.
#guard !(peepholes.run { funcs := [{ body := [.const 1, .br_if 0, .callIndirect 0 0] }] }).isOk

private def exampleModule : Module :=
  { funcs := [{body := [.constI64 1, .eqzI64, .br_if 0, .nop]}] }

private def length (m : Module) := m.funcs.head!.body.length

private def chosen (cost : Cost) :=
  ((byCost cost).run exampleModule).toOption.map length

-- Measured improvement, tie, regression, missing candidate and missing baseline.
#guard chosen (fun m => .ok (length m)) == some 1
#guard chosen (fun _ => .ok 0) == some 4
#guard chosen (fun m => .ok (4 - length m)) == some 4
#guard chosen (fun m => if length m = 4 then .ok 4 else .error "unsupported") == some 4
#guard chosen (fun _ => .error "unmeasurable") == none

private def reject : Pass Equivalent where
  apply _ := .error "unsupported"

#guard (((leastCost (fun m => .ok (length m)) [reject, peepholes]).run exampleModule).toOption.map
  length) == some 1

-- Equality with the exclusive upper bound must still take the rejection arm.
private def limit : Program := [.localTee 1, .constI64 10, .geUI64, .iff 0 0 [.unreachable] []]

example : (Bounds.fixed (.constI64 9) limit).val = [.constI64 9, .localSet 1] := by rfl
example : (Bounds.fixed (.constI64 10) limit).val = .constI64 10 :: limit := by rfl

private def readAt (suffix : Program) : Program :=
  [.localGet 3, .localTee 4, .localGet 1, .ltUI64, .iff 0 1 [.constI64 1] [.constI64 0] [] [.i64],
   .localSet 4] ++ suffix

private def counted (p : Program) : Program :=
  [.localSet 2, .block 0 0 [.loop 0 0 (Bounds.header 3 2 p)]]

example : (Bounds.counted (.localGet 1) (counted (readAt [.br 0]))).val =
    .localGet 1 :: counted [.localGet 3, .localSet 4, .block 0 1 [.constI64 1] [] [.i64],
      .localSet 4, .br 0] := by rfl

-- A mutation after the read also matters on the next iteration.
private def clobber (slot : Nat) := counted (readAt [.constI64 0, .localSet slot, .br 0])
example : (Bounds.counted (.localGet 1) (clobber 1)).val = .localGet 1 :: clobber 1 := by rfl
example : (Bounds.counted (.localGet 1) (clobber 2)).val = .localGet 1 :: clobber 2 := by rfl

private def loopOp (k : Nat) (body : Program) :=
  Instruction.block 0 0 [.loop 0 0 (Bounds.header 3 2 (Motion.assign k 10 body))]

example : (Motion.hoist (loopOp 4 [.br 0]) []).val =
    [.block 0 0 [Motion.pre 3 2 4 10, .loop 0 0 (Bounds.header 3 2 [.br 0])]] := by rfl
example : (Motion.hoist (loopOp 3 [.br 0]) []).val = [loopOp 3 [.br 0]] := by rfl
private def overwrite : Program := [.localGet 3, .eqzI64, .iff 0 0 [.constI64 0, .localSet 4] [], .br 0]
example : (Motion.hoist (loopOp 4 overwrite) []).val = [loopOp 4 overwrite] := by rfl
private def zeroTest : Program :=
  [.constI64 0, .localSet 4, .localSet 5, .localGet 4, .eqzI64, .iff 0 0 [.unreachable] []]
example : (Motion.expose (.localGet 1) zeroTest).val = .localGet 1 :: zeroTest := by rfl

private def helper := Specialize.residue 5 5 [] (some 0)
private def imported : Module :=
  { imports := [⟨"env", "opaque", [.i64], [.i64]⟩], funcs := [helper] }

example : (Specialize.site imported (.localGet 0) [.call 1]).val =
    [.localGet 0, Specialize.divisor 5, .remUI64, .constI64 5, .mulI64] := by rfl
example : (Specialize.site imported (.localGet 0) [.call 0]).val =
    [.localGet 0, .call 0] := by rfl
example : (Specialize.site imported (.localGet 0) [.call 2]).val =
    [.localGet 0, .call 2] := by rfl
example : (Specialize.site {funcs := [{helper with body := helper.body ++ [.nop]}]}
    (.localGet 0) [.call 0]).val = [.localGet 0, .call 0] := by rfl
example : (Specialize.site {funcs := [Specialize.residue 0 5 [] none]}
    (.localGet 0) [.call 0]).val = [.localGet 0, .call 0] := by rfl

#print axioms advanced_sound
#print axioms advanced_file
#print axioms Bounds.enter
#print axioms Motion.move
#print axioms Specialize.specializeQuotient
#print axioms leastCost_sound
#print axioms Rewrite.correct
#print axioms peepholes_sound
#print axioms peepholes_file

end PeepholeTests
