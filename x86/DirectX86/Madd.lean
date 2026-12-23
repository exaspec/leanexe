module

public import DirectX86.SelectBody

/-! A small module with no allocator, memory, or auxiliary functions.
This keeps the entire general compilation within kernel reduction. -/

@[expose] public section

namespace LeanExe.X86.Madd
open Wasm

def fn : Function :=
  { params := [.i64, .i64, .i64], results := [.i64], typeIdx := some 0
    body := [.localGet 0, .localGet 1, .mulI64, .localGet 2, .addI64] }

def source : Module :=
  let ty := FuncType.mk fn.params fn.results
  { funcs := [fn], types := [ty], gcTypes := [{ comp := .func ty }]
    exports := [⟨"madd", 0⟩] }

def args (a b c : UInt64) : Fin 3 → UInt64
  | 0 => a
  | 1 => b
  | 2 => c

def body : Runtime.Tree 3 := .bin .add (.bin .mul (.arg 0) (.arg 1)) (.arg 2)

theorem selected : Native.selected source 0 3 = some body := by rfl

theorem value (a b c : UInt64) : (body.close (args a b c)).eval.toUInt64 = a * b + c := by
  rfl

end LeanExe.X86.Madd
