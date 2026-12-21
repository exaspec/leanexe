module

public import DirectX86.StateModule
public import Verified.Wasi.ReflectValidity
meta import Verified.Wasi.ReflectValidity
meta import DirectX86.StateModule

@[expose] public section

namespace LeanExe.X86.StateModule

set_option maxRecDepth 60000
set_option maxHeartbeats 2400000

run_cmd Verified.Wasi.Reflect.emitValidity `state ``sample

#print axioms state.validity

end LeanExe.X86.StateModule
