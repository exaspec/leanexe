module

import DirectX86.Simulation

/-! Regression checks for the accepted fragment and its boundaries. -/

namespace LeanExe.X86.Check

open Wasm

def sample (body : Program) : Module :=
  { funcs := [{ params := [.i64, .i64], results := [.i64], body }] }

example : lower (sample [.localGet 1, .localGet 0, .subI64]) 0 2 =
    some (.sub (.param 1) (.param 0)) := by decide +kernel

example : lower (sample [.constI64 5]) 0 2 = some (.literal 5) := by decide +kernel
example : lower (sample [.constI64 5]) 0 1 = none := by decide +kernel
example : lower (sample [.constI64 5]) 1 2 = none := by decide +kernel
example : lower (sample [.localGet 2]) 0 2 = none := by decide +kernel
example : lower (sample [.localGet 0, .addI64]) 0 2 = none := by decide +kernel
example : lower (sample [.localGet 0, .localGet 1]) 0 2 = none := by decide +kernel
example : lower (sample []) 0 2 = none := by decide +kernel
example : lower (sample [.constI64 0, .constI64 1, .divUI64]) 0 2 = none := by decide +kernel

end LeanExe.X86.Check
