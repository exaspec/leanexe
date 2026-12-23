module

public import DirectX86.TypedCall

/-! A resettable 32-bit sum. Both arms invoke the same private function
on an i32 accumulator and the entire i64 input word. -/

@[expose] public section

namespace LeanExe.X86.ResetSum
open LeanExe.X86.Native LeanExe.X86.Slot Wasm

def add : Function :=
  { params := [.i32, .i64], results := [.i32], typeIdx := some 0
    body := [.localGet 0, .localGet 1, .wrapI64, .add] }

def fn : Function :=
  { params := [.i32, .i64, .i32], results := [.i32], typeIdx := some 1
    body := [.localGet 0, .iff 0 1
      [.const 0, .localGet 1, .call 0]
      [.localGet 2, .localGet 1, .call 0] [] [.i32]] }

def source : Module :=
  let types := [FuncType.mk add.params add.results, FuncType.mk fn.params fn.results]
  { funcs := [add, fn], types, gcTypes := types.map fun ty => {comp := .func ty}
    exports := [⟨"resetSum", 1⟩] }

def answer (args : Words) : UInt32 :=
  (if low32 (args 0) = 0 then low32 (args 2) else 0) + low32 (args 1)

theorem add_eval {α : Type} (fuel : Nat) (st : Store α) (host : HostEnv α)
    (s : UInt32) (x : UInt64) :
    run (fuel+1) source 0 st [.i64 x, .i32 s] host =
      .Success [.i32 (s + low32 x)] st := by
  rw [Control.run_def (f := add) (by rfl) (by rfl)]
  have body : Wasm.exec (fuel+1) source st (add.toLocals [.i32 s, .i64 x]) add.body host =
      .Fallthrough st ⟨[.i32 s, .i64 x], [], [.i32 (s + low32 x)]⟩ := by
    change Wasm.exec _ _ _ ⟨[.i32 s, .i64 x], [], []⟩
      [.localGet 0, .localGet 1, .wrapI64, .add] _ = _
    rw [UInt32.add_comm]
    simp only [Wasm.exec, execOne.eq_def, Locals.get, List.length_cons, List.length_nil,
      List.getElem?_cons_zero]
    rfl
  rw [show Control.inputs add [.i64 x, .i32 s] = add.toLocals [.i32 s, .i64 x] by rfl, body]
  rfl

theorem eval (args : Words) : Typed.Source source 1 fn args (.i32 (answer args)) 2 := by
  intro α fuel st host rest
  have body :
      Wasm.exec (fuel+3) source st (fn.toLocals (Typed.params fn.params args)) fn.body host =
        .Fallthrough st ⟨Typed.params fn.params args, [], [.i32 (answer args)]⟩ := by
    change Wasm.exec _ _ _ ⟨[.i32 (low32 (args 0)), .i64 (args 1), .i32 (low32 (args 2))], [], []⟩
      [.localGet 0, .iff 0 1 [.const 0, .localGet 1, .call 0]
        [.localGet 2, .localGet 1, .call 0] [] [.i32]] _ = _
    by_cases h : low32 (args 0) = 0
    · simp [Wasm.exec, execOne.eq_def, Locals.get, h, answer, add_eval]
      rw [← h]
      rfl
    · simp [Wasm.exec, execOne.eq_def, Locals.get, h, answer, add_eval]
      rfl
  rw [Control.run_def (f := fn) (by rfl) (by rfl)]
  have len : (Typed.params fn.params args).reverse.length = fn.numParams := by
    simp [Function.numParams]
  rw [Control.inputs, ← len, List.take_left, List.reverse_reverse, body]
  simp only [Control.finish, ← len, List.drop_left]
  rfl

#print axioms eval

end LeanExe.X86.ResetSum
