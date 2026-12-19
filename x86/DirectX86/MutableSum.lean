module

public import DirectX86.SelectBody

/-! A state transition for the streaming mutable-sum example. The host
passes the previous result in slot zero and a new input in slot one. -/

@[expose] public section

namespace LeanExe.X86.MutableSum
open Wasm

def fn : Function :=
  { params := [.i64, .i64], results := [.i64], typeIdx := some 0
    body := [.localGet 0, .localGet 1, .addI64, .localSet 0, .localGet 0] }

def source : Module :=
  let ty := FuncType.mk fn.params fn.results
  { funcs := [fn], types := [ty], gcTypes := [{ comp := .func ty }]
    exports := [⟨"step", 0⟩] }

end LeanExe.X86.MutableSum
