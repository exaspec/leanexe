module

public import DirectX86.Det
public import DirectX86.InlineRun

/-! Keep a value across an out-of-line call to the determinant. Both
functions take four arguments so the ordinary compiler uses the stack. -/

@[expose] public section

namespace LeanExe.X86.DetPlus
open Wasm

def wrapper : Function :=
  { Det.fn with body := [.constI64 1, .localGet 0, .localGet 1, .localGet 2, .localGet 3,
      .call 0, .addI64] }

def source : Module :=
  { Det.source with funcs := [Det.fn, wrapper], exports := [⟨"detPlusOne", 1⟩] }

theorem inner (a b c d : UInt64) {α : Type} (fuel : Nat) (st : Store α) (env : HostEnv α) :
    Wasm.run (fuel+1) source 0 st [.i64 d, .i64 c, .i64 b, .i64 a] env =
      .Success [.i64 (a*d-b*c)] st :=
  lower_run (Det.args a b c d) fuel source st env (index := 0) (e := Det.expr) rfl

theorem run (a b c d : UInt64) {α : Type} (fuel : Nat) (st : Store α) (env : HostEnv α) :
    Wasm.run (fuel+2) source 1 st [.i64 d, .i64 c, .i64 b, .i64 a] env =
      .Success [.i64 (1+(a*d-b*c))] st :=
  lowerCalls_run (Det.args a b c d) fuel source st env (index := 1)
    (t := .add (.literal 1) Det.expr) rfl

#print axioms inner
#print axioms run

end LeanExe.X86.DetPlus
