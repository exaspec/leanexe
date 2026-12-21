import DirectX86.SourceTrace

namespace LeanExe.X86.Check

open Wasm

def calls (body : Program) : Module :=
  { funcs := [
      { params := [.i64, .i64], results := [.i64], body := [.localGet 0, .localGet 1, .subI64] },
      { params := [.i64], results := [.i64], body }] }

-- The 42 lies below both call arguments and must survive the call.
example : lowerCalls (calls [.constI64 42, .localGet 0, .constI64 7, .call 0, .addI64]) 1 1 =
    some (.add (.literal 42) (.sub (.param 0) (.literal 7))) := by decide +kernel

example : lowerCalls (calls [.localGet 0, .call 0]) 1 1 = none := by decide +kernel
example : lowerCalls (calls [.localGet 0, .call 1]) 1 1 = none := by decide +kernel
example : lowerCalls (calls [.localGet 0, .call 2]) 1 1 = none := by decide +kernel

open Execution

private def liveBytes : Option (Nat × Nat × Nat) := do
  let m := calls [.constI64 42, .localGet 0, .constI64 7, .call 0, .addI64]
  let im ← (Native.compile m).toOption
  let frames := live m im [allocate m im 1] (.instruction (.call 0))
  return (charge m im 0, charge m im 1, (frames.map Activation.bytes).sum)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2400000 in
example : liveBytes = some (56, 56, 56) := by decide +kernel

end LeanExe.X86.Check
