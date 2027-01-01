import TestSupport.FftVector.Single
import LeanExe.Pipeline.FileBytes
import Verified.Wasi.ReflectValidity

namespace FftVector.Single

open Wasm.Encoding

set_option maxRecDepth 100000
set_option maxHeartbeats 20000000

run_cmd Verified.Wasi.Reflect.emitValidity `vector ``vector
run_cmd Verified.Wasi.Reflect.emitValidity `scalar ``scalar

def vector.bytes : ByteArray := binary_file% "single.wasm"
def scalar.bytes : ByteArray := binary_file% "single-scalar.wasm"

theorem vector.encoded : encode vector = .ok vector.bytes :=
  LeanExe.Pipeline.encode_eq_of_toList (by decide +kernel)

theorem scalar.encoded : encode scalar = .ok scalar.bytes :=
  LeanExe.Pipeline.encode_eq_of_toList (by decide +kernel)

theorem vector.file : VerifiedFile vector.bytes :=
  verify (step := butterfly) vectorStages vector.encoded (by decide +kernel) vector.validity

theorem scalar.file : VerifiedFile scalar.bytes :=
  verify (step := Scalar.butterfly) scalarStages scalar.encoded (by decide +kernel) scalar.validity

#print axioms vector.file
#print axioms scalar.file

end FftVector.Single
