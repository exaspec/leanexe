module

public import DirectX86.SelectBody
public import DirectX86.SymbolicRun

/-! An unsigned distance, a caller with a live operand, and a second
caller accumulating the result three times. All arithmetic wraps. -/

namespace LeanExe.X86.Score
deriving instance DecidableEq for X86.Demo.UnOp, X86.Demo.BinOp, Runtime.Tree
end LeanExe.X86.Score

@[expose] public section

namespace LeanExe.X86.Score
open Wasm LeanExe.X86.Runtime LeanExe.X86.Runtime.Structured

def distance : Function :=
  { params := [.i64, .i64], results := [.i64], typeIdx := some 0
    body := [.localGet 0, .localGet 1, .ltUI64,
      .iff 0 1 [.localGet 1, .localGet 0, .subI64]
        [.localGet 0, .localGet 1, .subI64] [] [.i64]] }

def increment : Function :=
  { distance with body := [.constI64 1, .localGet 0, .localGet 1, .call 0, .addI64] }

def score : Function :=
  { distance with
    locals := [.i64, .i64, .i64]
    body := [.localGet 0, .localGet 1, .call 1, .localSet 2, .constI64 3, .localSet 3,
      .block 0 0 [.loop 0 0 [
        .localGet 3, .eqzI64, .br_if 1,
        .localGet 4, .localGet 2, .addI64, .localSet 4,
        .localGet 3, .constI64 1, .subI64, .localSet 3, .br 0] [] []] [] [],
      .localGet 4] }

def source : Module :=
  let ty := FuncType.mk distance.params distance.results
  { funcs := [distance, increment, score], types := [ty], gcTypes := [{ comp := .func ty }]
    exports := [⟨"score", 2⟩] }

def triple (x : Tree 2) : Tree 2 :=
  let d := Tree.bin .add (.const 1) x
  .bin .add (.bin .add (.bin .add (.const 0) d) d) d

def tree : Tree 2 :=
  let x := Tree.arg (0 : Fin 2)
  let y := Tree.arg (1 : Fin 2)
  .selectNegative (less x y) (triple (.bin .sub y x)) (triple (.bin .sub x y))

def answer (x y : UInt64) : UInt64 :=
  let d := 1 + if x < y then y - x else x - y
  d + d + d


set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem lowered : Structured.lower source 2 2 = some tree := by decide +kernel

theorem selected : Native.selected source 2 2 = some tree := lowered

theorem eval (a : Fin 2 → UInt64) : value a tree = answer (a 0) (a 1) := by
  have cmp : test a (less (.arg 0) (.arg 1)) = true ↔ a 0 < a 1 :=
    test_less a (.arg 0) (.arg 1)
  unfold answer
  change (if test a (less (.arg 0) (.arg 1)) then
    ((triple (.bin .sub (.arg 1) (.arg 0))).close a).eval else
    ((triple (.bin .sub (.arg 0) (.arg 1))).close a).eval).toUInt64 = _
  simp only [cmp]
  split <;> simp only [triple, Tree.close, X86.Demo.Expr.eval, X86.Demo.BinOp.eval,
    Int64.zero_add] <;> rfl

theorem run (a : Fin 2 → UInt64) {α : Type} (fuel : Nat) (st : Store α) (host : HostEnv α) :
    Wasm.run (fuel+64) source 2 st (params a).reverse host =
      .Success [.i64 (answer (a 0) (a 1))] st := by
  rw [← eval]
  exact lower_ok lowered a fuel st host

#print axioms selected
#print axioms eval
#print axioms run

end LeanExe.X86.Score
