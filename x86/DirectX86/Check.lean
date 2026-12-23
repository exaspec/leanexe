module

import DirectX86.Simulation
import DirectX86.File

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
example : lower { sample [.localGet 0] with imports := [{ «module» := "env", name := "f" }] }
    0 2 = none := by decide +kernel
example : lower { funcs := [{ params := [.i32], results := [.i64], body := [.localGet 0] }] }
    0 1 = none := by decide +kernel
example : lower { funcs := [{ results := [], body := [.constI64 1] }] }
    0 0 = none := by decide +kernel

-- Appending a zero changes only the length. Changing the first byte
-- changes only the number. Each discrepancy must reject the file.
example : fileOk (some [1, 2]) 513 2 = true := by decide +kernel
example : fileOk (some [1, 2]) 513 3 = false := by decide +kernel
example : fileOk (some [1, 2]) 512 2 = false := by decide +kernel
example : fileOk none 0 0 = false := by decide +kernel

end LeanExe.X86.Check
