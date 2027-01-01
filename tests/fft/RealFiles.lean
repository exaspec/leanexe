import TestSupport.FftExtended.RealAccuracy
import Verified.Memory.Optimized
import Verified.Wasi.ReflectValidity

open Verified.Memory
open Library.Numerics.Fourier.Fft

set_option maxRecDepth 100000
set_option maxHeartbeats 20000000

optimized_file o3 Library.Numerics.Fourier.Fft.Extended.packed.module aggressive "real.wasm"
run_cmd Verified.Wasi.Reflect.emitValidity `o3 ``o3.module

theorem o3.realRuns : Extended.RealCalls o3.bytes := Extended.realRuns o3.file

theorem o3.restoreRuns : Extended.RestoreCalls o3.bytes := Extended.restoreRuns o3.file

theorem o3.realRoundtrip : Extended.RealRound o3.bytes := Extended.realRoundtrip o3.file

theorem o3.realDirect : Extended.RealDirect o3.bytes := Extended.realDirect o3.file

#print axioms o3.validity
#print axioms o3.file
#print axioms o3.realRuns
#print axioms o3.restoreRuns
#print axioms o3.realRoundtrip
#print axioms o3.realDirect
