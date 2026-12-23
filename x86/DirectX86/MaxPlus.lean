module

public import DirectX86.TypedCall

/-! Keep the base below a conditional. The then arm reads the value
spilled to the first local. Both arms feed the final i32 addition. -/

@[expose] public section

namespace LeanExe.X86.MaxPlus
open LeanExe.X86.Native LeanExe.X86.Slot Wasm

def fn : Function :=
  { params := [.i32, .i32, .i32], results := [.i32], typeIdx := some 0, locals := [.i32]
    body := [.localGet 0, .localGet 1, .localTee 3, .localGet 2, .gtU,
      .iff 0 1 [.localGet 3] [.localGet 2] [] [.i32], .add] }

def source : Module :=
  let ty := FuncType.mk fn.params fn.results
  { funcs := [fn], types := [ty], gcTypes := [{ comp := .func ty }]
    exports := [⟨"maxPlus", 0⟩] }

def answer (args : Words) : UInt32 :=
  low32 (args 0) + max (low32 (args 1)) (low32 (args 2))

theorem eval (args : Words) : Typed.Source source 0 fn args (.i32 (answer args)) 1 := by
  intro α fuel st host rest
  have body :
      Wasm.exec (fuel+1+1) source st (fn.toLocals (Typed.params fn.params args)) fn.body host =
        .Fallthrough st ⟨Typed.params fn.params args, [.i32 (low32 (args 1))],
          [.i32 (answer args)]⟩ := by
    change Wasm.exec _ _ _
      ⟨[.i32 (low32 (args 0)), .i32 (low32 (args 1)), .i32 (low32 (args 2))], [.i32 0], []⟩
      [.localGet 0, .localGet 1, .localTee 3, .localGet 2, .gtU,
        .iff 0 1 [.localGet 3] [.localGet 2] [] [.i32], .add] _ = _
    rw [answer, UInt32.add_comm, UInt32.max_def]
    by_cases h : low32 (args 1) > low32 (args 2)
    · rw [ite_eq_right (show ¬low32 (args 1) ≤ low32 (args 2) by simpa [gt_iff_lt] using h)]
      simp [Wasm.exec, execOne.eq_def, Locals.get, Locals.set?, h]
      rfl
    · rw [ite_eq_left (show low32 (args 1) ≤ low32 (args 2) by simpa [gt_iff_lt] using h)]
      simp [Wasm.exec, execOne.eq_def, Locals.get, Locals.set?, h]
      rfl
  rw [Control.run_def (f := fn) (by rfl) (by rfl)]
  have len : (Typed.params fn.params args).reverse.length = fn.numParams := by
    simp [Function.numParams]
  rw [Control.inputs, ← len, List.take_left, List.reverse_reverse, body]
  simp only [Control.finish, ← len, List.drop_left]
  rfl

#print axioms eval

end LeanExe.X86.MaxPlus
