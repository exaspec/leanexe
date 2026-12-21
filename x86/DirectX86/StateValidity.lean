module

public import DirectX86.StateModule
public import DirectX86.FloatRule
public import Verified.Wasi.ReflectValidity
meta import Verified.Wasi.ReflectValidity
meta import DirectX86.StateModule

@[expose] public section

namespace LeanExe.X86.StateModule
open Execution

set_option maxRecDepth 60000
set_option maxHeartbeats 2400000

run_cmd Verified.Wasi.Reflect.emitValidity `state ``sample

theorem fixed : Sim.Syntax.Checked sample Sim.fixedWidth := by
  apply Sim.Syntax.checked (d := 20)
  decide +kernel

#print axioms state.validity
#print axioms fixed

end LeanExe.X86.StateModule
