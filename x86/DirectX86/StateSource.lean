module

public import DirectX86.StateModule
public import DirectX86.ControlRecursion
public import DirectX86.SourceTrace

@[expose] public section

namespace LeanExe.X86.StateModule
open Wasm LeanExe.X86.Native

def trap : Function :=
  { typeIdx := some 15,
    body := [.nop, .constI64 77, .globalSet 0, .unreachable] }

def touch : Function :=
  { typeIdx := some 6, params := [.i64], results := [.i64],
    body := [.localGet 0, .globalGet 0, .addI64, .localTee 0, .globalSet 0, .localGet 0] }

variable {α : Type} (fuel : Nat) (host : HostEnv α) (st : Store α)
  (v : UInt64) (rest : List Value)

theorem trap_decl : sample.funcs[12]? = some trap := by rfl
theorem touch_decl : sample.funcs[3]? = some touch := by rfl

def counter (st : Store α) (v : UInt64) (rest : List Value) : Store α :=
  { st with globals := ⟨.i64 v :: rest⟩ }

theorem trap_run :
    run (fuel+1) sample 15 (counter st v rest) [] host =
      .Trap (counter st 77 rest) "unreachable" := by
  rw [Control.run_def (f := trap) (by rfl) trap_decl]
  change Control.finish sample host _ trap []
    (exec _ _ _ ⟨[], [], []⟩ [.nop, .constI64 77, .globalSet 0, .unreachable] host) = _
  simp only [exec, execOne.eq_def, counter, List.getElem?_cons_zero]
  rfl

theorem touch_run (delta : UInt64) :
    run (fuel+1) sample 6 (counter st v rest) [.i64 delta] host =
      .Success [.i64 (delta+v)] (counter st (delta+v) rest) := by
  rw [Control.run_def (f := touch) (by rfl) touch_decl]
  change Control.finish sample host _ touch _
    (exec _ _ _ ⟨[.i64 delta], [], []⟩
      [.localGet 0, .globalGet 0, .addI64, .localTee 0, .globalSet 0, .localGet 0] host) = _
  simp only [exec, execOne.eq_def, Locals.get, Locals.set?, counter, List.getElem?_cons_zero,
    List.length_cons, List.length_nil]
  rfl

open Wasm.SmallStep LeanExe.X86.Execution

def activate (host : HostEnv α) (st : Store α) (locals : Locals) (code : Program)
    (arity : Nat) : Config α :=
  ⟨.running ⟨locals, code, arity, [], [], []⟩, ⟨⟨#[⟨sample, host, #[]⟩], ⟨0⟩⟩, st⟩⟩

def finalState (host : HostEnv α) (st : Store α) (out : ObservableOutcome) : Config α :=
  ⟨out.toExpr, ⟨⟨#[⟨sample, host, #[]⟩], ⟨0⟩⟩, st⟩⟩

theorem trap_steps (im : Native.Image) {budget : Nat} (ok : charge sample im 15 ≤ budget) :
    let begin := activate host (counter st v rest) ⟨[], [], []⟩ trap.body 0
    let stop := finalState host (counter st 77 rest) (.trapped .unreachable)
    let live := [allocate sample im 15]
    beginCall sample im host 15 (counter st v rest) [] ⟨begin, live⟩ ∧
    Prefix sample im budget ⟨begin, live⟩ [] ⟨stop, live⟩ := by
  have fits : [charge sample im 15].sum ≤ budget := by simpa using ok
  refine ⟨⟨rfl, rfl⟩, ?_⟩
  dsimp only [activate, trap]
  refine .cons (xs := []) (ys := []) fits (.step .nop) ?_
  refine .cons (xs := []) (ys := []) fits (.step .constI64) ?_
  refine .cons (xs := []) (ys := []) fits (.step (.globalSet rfl)) ?_
  refine .cons (xs := []) (ys := []) fits (.step .unreachable) ?_
  exact .nil fits

theorem touch_steps (im : Native.Image) (delta : UInt64) {budget : Nat}
    (ok : charge sample im 6 ≤ budget) :
    let begin := activate host (counter st v rest) ⟨[.i64 delta], [], []⟩ touch.body 1
    let stop := finalState host (counter st (delta+v) rest) (.done [.i64 (delta+v)])
    let live := [allocate sample im 6]
    beginCall sample im host 6 (counter st v rest) [.i64 delta] ⟨begin, live⟩ ∧
    Prefix sample im budget ⟨begin, live⟩ [] ⟨stop, live⟩ := by
  have fits : [charge sample im 6].sum ≤ budget := by simpa using ok
  refine ⟨⟨rfl, rfl⟩, ?_⟩
  dsimp only [activate, touch]
  refine .cons (xs := []) (ys := []) fits (.step (.localGet (value := .i64 delta) rfl)) ?_
  refine .cons (xs := []) (ys := []) fits (.step (.globalGet (value := .i64 v) rfl)) ?_
  refine .cons (xs := []) (ys := []) fits (.step .addI64) ?_
  refine .cons (xs := []) (ys := []) fits
    (.step (.localTee (locals' := ⟨[.i64 (delta+v)], [], [.i64 (delta+v)]⟩) rfl)) ?_
  refine .cons (xs := []) (ys := []) fits (.step (.globalSet rfl)) ?_
  refine .cons (xs := []) (ys := []) fits (.step (.localGet (value := .i64 (delta+v)) rfl)) ?_
  refine .cons (xs := []) (ys := []) fits (.step .finish) ?_
  exact .nil fits

#print axioms trap_steps
#print axioms touch_steps
#print axioms trap_run
#print axioms touch_run

end LeanExe.X86.StateModule
