module

public import DirectX86.TypedCall

/-! A mixed signature with a narrow input and result. -/

@[expose] public section

namespace LeanExe.X86.MixedSum
open LeanExe.X86.Native LeanExe.X86.Slot Wasm

def fn : Function :=
  { params := [.i32, .i64], results := [.i32], typeIdx := some 0
    body := [.localGet 0, .extendUI32, .localGet 1, .addI64, .wrapI64] }

def source : Module :=
  let ty := FuncType.mk fn.params fn.results
  { funcs := [fn], types := [ty], gcTypes := [{ comp := .func ty }]
    exports := [⟨"sum32", 0⟩] }

def answer (args : Words) : UInt32 := (args 0).toUInt32 + (args 1).toUInt32

theorem math (x y : UInt64) :
    low32 ((low32 x).toUInt64 + y) = x.toUInt32 + y.toUInt32 := by
  apply UInt32.toNat_inj.mp
  simp [low32, UInt64.toNat_add, UInt32.toNat_add]

theorem eval (args : Words) : Typed.Source source 0 fn args (.i32 (answer args)) := by
  intro α fuel st host rest
  have body :
      Wasm.exec (fuel+1) source st (fn.toLocals (Typed.params fn.params args)) fn.body host =
        .Fallthrough st ⟨Typed.params fn.params args, [], [.i32 (answer args)]⟩ := by
    change Wasm.exec _ _ _ ⟨[.i32 (low32 (args 0)), .i64 (args 1)], [], []⟩
      [.localGet 0, .extendUI32, .localGet 1, .addI64, .wrapI64] _ =
        .Fallthrough st ⟨[.i32 (low32 (args 0)), .i64 (args 1)], [], [.i32 (answer args)]⟩
    rw [answer, ← math]
    simp only [Wasm.exec, execOne.eq_def, Locals.get, List.length_cons, List.length_nil,
      List.getElem?_cons_zero, Control.word32]
    rfl
  rw [Control.run_def (f := fn) (by rfl) (by rfl)]
  have len : (Typed.params fn.params args).reverse.length = fn.numParams := by
    simp [Function.numParams]
  rw [Control.inputs, ← len, List.take_left, List.reverse_reverse, body]
  simp only [Control.finish, ← len, List.drop_left]
  rfl

#print axioms math
#print axioms eval

end LeanExe.X86.MixedSum
