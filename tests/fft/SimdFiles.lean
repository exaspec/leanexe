import TestSupport.FftVector.Pair
import TestSupport.FftPartitions
import Verified.Memory.Optimized
import Verified.Wasi.ReflectValidity

open Verified.Memory

set_option maxRecDepth 100000
set_option maxHeartbeats 20000000

optimized_file o3 Library.Numerics.Fourier.Fft.compiled.module aggressive "o3.wasm"
run_cmd Verified.Wasi.Reflect.emitValidity `o3 ``o3.module

theorem o3.calls : FftBench.Parallel.Partitioned o3.bytes :=
  FftBench.Parallel.partitioned o3.file

namespace FftVector

open Wasm.Encoding

run_cmd Verified.Wasi.Reflect.emitValidity `paired ``paired
run_cmd Verified.Wasi.Reflect.emitValidity `scalar ``scalar

def paired.bytes : ByteArray := binary_file% "paired.wasm"
def scalar.bytes : ByteArray := binary_file% "scalar.wasm"

theorem paired.encoded : encode paired = .ok paired.bytes :=
  LeanExe.Pipeline.encode_eq_of_toList (by decide +kernel)

theorem scalar.encoded : encode scalar = .ok scalar.bytes :=
  LeanExe.Pipeline.encode_eq_of_toList (by decide +kernel)

theorem paired.file : VerifiedPair paired.bytes :=
  verify (step := butterfly) pairCode paired.encoded (by decide +kernel) paired.validity

theorem scalar.file : VerifiedPair scalar.bytes :=
  verify (step := Scalar.butterfly) scalarCode scalar.encoded (by decide +kernel) scalar.validity

#print axioms paired.file
#print axioms scalar.file
#print axioms o3.calls

end FftVector
