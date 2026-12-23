module

public import DirectX86.MulLoop
public import DirectX86.Madd
public import DirectX86.Simulation

/-! Invoke a three-argument callee on every traversal of a native loop. -/

@[expose] public section

namespace LeanExe.X86.LoopCall
open Wasm LeanExe.X86.Native.Control MulLoop

def update : Program :=
  [.localGet 1, .constI64 1, .localGet 2, .call 0, .localSet 2,
    .localGet 0, .constI64 1, .subI64, .localSet 0]

def fn : Function :=
  { MulLoop.fn with body := (Region.loop guardCode update).program ++ suffix }

def source : Module :=
  { MulLoop.source with funcs := [Madd.fn, fn], exports := [⟨"loopCall", 1⟩] }

theorem native_path : Native.selected source 1 3 = none := by rfl

variable {α : Type} (st : Store α) (host : HostEnv α)

theorem inner (fuel : Nat) (x acc : UInt64) :
    Wasm.run (fuel+1) source 0 st [.i64 acc, .i64 1, .i64 x] host =
      .Success [.i64 (x*1+acc)] st :=
  lower_run (Madd.args x 1 acc) fuel source st host (index := 0)
    (e := .add (.mul (.param 0) (.param 1)) (.param 2)) rfl

theorem tick (fuel : Nat) (n x acc : UInt64) :
    exec (fuel+2) source st (state n x acc) (cycleBody guardCode update) host =
      if n = 0 then .Break 1 st (state n x acc)
      else .Break 0 st (state (n-1) x (acc+x)) := by
  simp only [cycleBody, Condition.op, Relation.op, guardCode, update, List.cons_append, List.nil_append, exec, execOne.eq_def,
    state, Locals.get, Locals.set?]
  by_cases h : n = 0 <;> simp [h, inner st host fuel x acc, UInt64.add_comm x acc]

theorem iterations (fuel : Nat) (n x acc : UInt64) (room : n.toNat ≤ fuel) :
    execOne (fuel+3) source st (state n x acc) (cycle guardCode update) host =
      .Break 0 st (state 0 x (acc + n*x)) := by
  simpa only [Nat.add_comm 1 fuel, Nat.add_assoc] using iterations_of_tick st host
    (step := update) (m := source) 1 (by
      simpa only [Nat.add_comm 1, Nat.add_assoc] using tick st host) fuel n x acc room

theorem run (fuel : Nat) (n x acc : UInt64) (room : n.toNat ≤ fuel) :
    Wasm.run (fuel+4) source 1 st [.i64 acc, .i64 x, .i64 n] host =
      .Success [.i64 (acc+n*x)] st := by
  have body : execOne (fuel+4) source st (state n x acc) (whileLT guardCode update) host =
      .Fallthrough st (state 0 x (acc+n*x)) := by
    unfold whileLT
    rw [execOne.eq_def]
    simp only [exec, iterations st host fuel n x acc room]
    rfl
  have result : exec (fuel+4) source st (state n x acc) fn.body host =
      .Fallthrough st {state 0 x (acc+n*x) with values := [.i64 (acc+n*x)]} := by
    change exec _ _ _ _ [whileLT guardCode update, .localGet 2] _ = _
    rw [exec, body]
    simp [exec, execOne.eq_def, Locals.get, state]
  rw [run_def (f := fn) (by rfl) (by rfl)]
  change finish _ _ _ fn _ (exec _ _ _ (state n x acc) fn.body _) = _
  rw [result]
  rfl

#print axioms native_path
#print axioms inner
#print axioms tick
#print axioms iterations
#print axioms run

end LeanExe.X86.LoopCall
