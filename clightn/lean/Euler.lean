import TestSupport.Bare.Theorems
import LeanExe.Native.ClightN.Instance
import LeanExe.Native.ClightN.Read
import ClightNEuler.EulerSpec
import ClightNEuler.EulerSteps

/-!
The statement `euler_terminates` of the instance that `clightn/check.py` writes for the
bare-metal program of the Euler solver on a grid of 16 cells, `solve 4` of
`Demos/Euler/Verified.lean`: N's program judgment holds of the definitions and `main` of
`clightgen`'s file either with one volatile store to `lx_out` of each byte of the solver's packed
result and the result 0, or with no event and the code of `unreachable`, since the entry may
abort.  `bare_n` carries the copy's theorem `compiled.solve.program` to the statement, and the
kernel computes the bytes after `solve_four` gives the result of `Demos.Euler.Buffered.solve 4`.
-/

namespace ClightN.Proof

open LClight LeanExe.Native ClightN.Spec

set_option maxHeartbeats 0 in
theorem euler_terminates : stmt_euler_terminates := by
  refine (bare_n ?_ (Demos.Euler.Verified.compiled.solve.program _ _)).imp_right And.right
  rw [Euler.solve_four]
  inst_ok

end ClightN.Proof

run_cmd ClightN.Read.dump
