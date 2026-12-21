module

public import DirectX86.RecAdd
public import Verified.Wasi.ReflectValidity
meta import Verified.Wasi.ReflectValidity
meta import DirectX86.RecAdd

@[expose] public section

namespace LeanExe.X86.RecAdd

set_option maxRecDepth 60000
set_option maxHeartbeats 2000000

run_cmd Verified.Wasi.Reflect.emitValidity `recursive ``source

#print axioms recursive.validity

end LeanExe.X86.RecAdd
