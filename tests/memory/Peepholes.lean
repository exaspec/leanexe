import LeanExe.Optimization.Peephole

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

#print axioms leastCost_sound
#print axioms Rewrite.correct
#print axioms peepholes_sound
#print axioms peepholes_file

end PeepholeTests
