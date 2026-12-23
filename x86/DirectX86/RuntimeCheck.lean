module

import DirectX86.Runtime

open X86 X86.Demo Wasm

namespace LeanExe.X86.Runtime.Check

def projection (n i : Nat) : Module :=
  { funcs := [{ params := List.replicate n .i64, results := [.i64], body := [.localGet i] }] }

-- Keep all three assignments distinct. A fourth argument must not alias RDX.
example : (lowerFunction (projection 3 0) 0 3).map functionBytes =
    some (assemble [mov .rax .rdi, ret]) := by decide +kernel
example : (lowerFunction (projection 3 1) 0 3).map functionBytes =
    some (assemble [mov .rax .rsi, ret]) := by decide +kernel
example : (lowerFunction (projection 3 2) 0 3).map functionBytes =
    some (assemble [mov .rax .rdx, ret]) := by decide +kernel
example : (lowerFunction (projection 4 3) 0 4).isSome = false := by decide +kernel
example : (lowerFunction (projection 3 3) 0 3).isSome = false := by decide +kernel

end LeanExe.X86.Runtime.Check
