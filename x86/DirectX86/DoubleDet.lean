module

public import DirectX86.DetPlus

/-! A live constant and then a live intermediate value below the
arguments of two real native calls. -/

@[expose] public section

namespace LeanExe.X86.DoubleDet
open Wasm

def callDet : Program := [.localGet 0, .localGet 1, .localGet 2, .localGet 3, .call 0]

def wrapper : Function :=
  { Det.fn with body := [.constI64 1] ++ callDet ++ callDet ++ [.addI64, .addI64] }

def source : Module :=
  { Det.source with funcs := [Det.fn, wrapper], exports := [⟨"doubleDet", 1⟩] }

def answer (a b c d : UInt64) :=
  let x := a*d-b*c
  1+(x+x)

theorem run (a b c d : UInt64) {α : Type} (fuel : Nat) (st : Store α) (env : HostEnv α) :
    Wasm.run (fuel+2) source 1 st [.i64 d, .i64 c, .i64 b, .i64 a] env =
      .Success [.i64 (answer a b c d)] st :=
  lowerCalls_run (Det.args a b c d) fuel source st env (index := 1)
    (t := .add (.literal 1) (.add Det.expr Det.expr)) rfl

#print axioms run

end LeanExe.X86.DoubleDet
