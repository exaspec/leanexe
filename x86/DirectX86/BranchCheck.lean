module

import DirectX86.Branch

namespace LeanExe.X86.Decision

/-- A nested comparison requires two scratch slots. -/
def nested : Decision 3 := .lt 0 1 (.arg 1) (.lt 2 0 (.arg 2) (.arg 0))

example : parse 3 2 3 (nested.code 3) = some nested := by decide +kernel
example : parse 3 1 3 (nested.code 3) = none := by decide +kernel
example : parse 3 2 3 (nested.code 4) = none := by decide +kernel
example : parse 3 2 3 [.localGet 3] = none := by decide +kernel
example : parse 3 2 3 [.localGet 0, .localGet 1, .ltUI64, .extendUI32, .eqzI64,
    .iff 0 0 [.localGet 0, .localSet 2] [.localGet 1, .localSet 3] [] [], .localGet 3] =
    none := by decide +kernel

end LeanExe.X86.Decision
