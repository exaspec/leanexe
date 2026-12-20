module

public import Library.Numerics.Poisson.Learned.Compiled
public import Verified.Wasi.ReflectValidity
public meta import Verified.Wasi.ReflectValidity
public meta import Library.Numerics.Poisson.Learned.Compiled

@[expose] public section

/-! The validity of the compiled module: `compiled.validity` states
`Wasm.Encoding.Spec.Validity.Module compiled.module`, which the WASI reflector's `emitValidity`
proves function by function from the module's instructions, as it does for the WASI commands. -/

namespace Library.Numerics.Poisson.Learned

set_option maxHeartbeats 0 in
set_option trace.verified.wasi true in
run_cmd Verified.Wasi.Reflect.emitValidity `compiled ``compiled.module

end Library.Numerics.Poisson.Learned
