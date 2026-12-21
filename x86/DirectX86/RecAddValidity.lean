module

public import DirectX86.RecAdd
public import DirectX86.IntegerBodies
public import Verified.Wasi.ReflectValidity
meta import Verified.Wasi.ReflectValidity
meta import DirectX86.RecAdd

@[expose] public section

namespace LeanExe.X86.RecAdd
open Execution

set_option maxRecDepth 60000
set_option maxHeartbeats 2000000

run_cmd Verified.Wasi.Reflect.emitValidity `recursive ``source

theorem direct (im : Native.Image) : Sim.BodyRules source im := by
  apply Sim.BodyRules.direct
  · apply Sim.Syntax.checked (d := 8)
    decide +kernel
  · intro f mem
    obtain rfl := List.mem_singleton.mp (show f ∈ [fn] from mem)
    decide +kernel

#print axioms recursive.validity
#print axioms direct

end LeanExe.X86.RecAdd
