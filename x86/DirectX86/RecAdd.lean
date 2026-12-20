module

public import DirectX86.MulLoop

/-! A recursive branch with a separate native frame at each call.
The multiplicand lives underneath the arguments until the child returns. -/

@[expose] public section

namespace LeanExe.X86.RecAdd
open Wasm LeanExe.X86.Native.Control

def more (idx : Nat) : Program :=
  [.localGet 1, .localGet 0, .constI64 1, .subI64, .localGet 1, .localGet 2,
    .call idx, .addI64, .localSet 2]

def caller (idx : Nat) : Function :=
  { MulLoop.fn with body := choice MulLoop.guardCode [] (more idx) ++ MulLoop.suffix }

def fn := caller 0

def source : Module :=
  { MulLoop.source with funcs := [fn], exports := [⟨"recAdd", 0⟩] }

end LeanExe.X86.RecAdd
