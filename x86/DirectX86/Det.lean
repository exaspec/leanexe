module

public import DirectX86.SelectBody
public import DirectX86.Simulation

/-! A four-word determinant. Four parameters put the entire body on
the stack path in the ordinary module compiler. -/

@[expose] public section

namespace LeanExe.X86.Det
open Wasm

def fn : Function :=
  { params := [.i64, .i64, .i64, .i64], results := [.i64], typeIdx := some 0
    body := [.localGet 0, .localGet 3, .mulI64, .localGet 1, .localGet 2, .mulI64, .subI64] }

def source : Module :=
  let ty := FuncType.mk fn.params fn.results
  { funcs := [fn], types := [ty], gcTypes := [{ comp := .func ty }]
    exports := [⟨"det", 0⟩] }

theorem stack_path : Native.selected source 0 fn.numParams = none := rfl

def expr : Term 4 :=
  .sub (.mul (.param 0) (.param 3)) (.mul (.param 1) (.param 2))

def args (a b c d : UInt64) : Fin 4 → UInt64
  | 0 => a
  | 1 => b
  | 2 => c
  | 3 => d

theorem run (a b c d : UInt64) {α : Type} (fuel : Nat) (st : Store α) (env : HostEnv α) :
    Wasm.run (fuel+1) source 0 st [.i64 d, .i64 c, .i64 b, .i64 a] env =
      .Success [.i64 (a*d-b*c)] st :=
  lower_run (args a b c d) fuel source st env (index := 0) (e := expr) rfl

#print axioms run

end LeanExe.X86.Det
