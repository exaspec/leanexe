import TestSupport.FftRoundtrip
import TestSupport.FftTiming
import Verified.Wasi.ReflectValidity

open Verified.Memory
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000

optimized_file canonical Library.Numerics.Fourier.Fft.compiled.module original "canonical.wasm"
optimized_file o3 Library.Numerics.Fourier.Fft.compiled.module aggressive "o3.wasm"
optimized_file optimized Library.Numerics.Fourier.Fft.compiled.module runtime "runtime.wasm"

run_cmd Verified.Wasi.Reflect.emitValidity `canonical ``canonical.module
run_cmd Verified.Wasi.Reflect.emitValidity `o3 ``o3.module
run_cmd Verified.Wasi.Reflect.emitValidity `optimized ``optimized.module

theorem canonical.batches : FftBench.Runs canonical.bytes := FftBench.runs canonical.file
theorem o3.batches : FftBench.Runs o3.bytes := FftBench.runs o3.file
theorem optimized.batches : FftBench.Runs optimized.bytes := FftBench.runs optimized.file

theorem canonical.precision : FftBench.Precision.Holds canonical.bytes := FftBench.Precision.holds canonical.file
theorem o3.precision : FftBench.Precision.Holds o3.bytes := FftBench.Precision.holds o3.file
theorem optimized.precision : FftBench.Precision.Holds optimized.bytes := FftBench.Precision.holds optimized.file

theorem canonical.roundtrip : FftBench.Roundtrip.Holds canonical.bytes := FftBench.Roundtrip.holds canonical.file
theorem o3.roundtrip : FftBench.Roundtrip.Holds o3.bytes := FftBench.Roundtrip.holds o3.file
theorem optimized.roundtrip : FftBench.Roundtrip.Holds optimized.bytes := FftBench.Roundtrip.holds optimized.file

#print axioms canonical.validity
#print axioms o3.validity
#print axioms optimized.validity
#print axioms canonical.batches
#print axioms o3.batches
#print axioms optimized.batches
#print axioms canonical.precision
#print axioms o3.precision
#print axioms optimized.precision
#print axioms canonical.roundtrip
#print axioms o3.roundtrip
#print axioms optimized.roundtrip
