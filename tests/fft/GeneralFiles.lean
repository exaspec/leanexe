import TestSupport.FftExtended.GeneralAccuracy
import Verified.Memory.Optimized
import Verified.Wasi.ReflectValidity

open Verified.Memory
open Library.Numerics.Fourier.Fft

set_option maxRecDepth 100000
set_option maxHeartbeats 20000000

optimized_file o3 Library.Numerics.Fourier.Fft.Extended.dual.module aggressive "general.wasm"
run_cmd Verified.Wasi.Reflect.emitValidity `o3 ``o3.module

theorem o3.arbitrary : Extended.General.BluesteinCalls o3.bytes := Extended.General.arbitrary o3.file

theorem o3.mixed : Extended.General.MixedCalls o3.bytes := Extended.General.mixed o3.file

theorem o3.blue_accuracy : Extended.General.BluesteinAccuracy o3.bytes := Extended.General.blue_accuracy o3.file

theorem o3.mixed_accuracy : Extended.General.MixedAccuracy o3.bytes := Extended.General.mixed_accuracy o3.file

theorem o3.blue_roundtrip : Extended.General.BluesteinRound o3.bytes := Extended.General.blue_roundtrip o3.file

theorem o3.mixed_roundtrip : Extended.General.MixedRound o3.bytes := Extended.General.mixed_roundtrip o3.file

theorem o3.blue_direct : Extended.General.BluesteinDirect o3.bytes := Extended.General.blue_direct o3.file

theorem o3.mixed_direct : Extended.General.MixedDirect o3.bytes := Extended.General.mixed_direct o3.file

#print axioms o3.validity
#print axioms o3.file
#print axioms o3.arbitrary
#print axioms o3.mixed
#print axioms o3.blue_accuracy
#print axioms o3.mixed_accuracy
#print axioms o3.blue_roundtrip
#print axioms o3.mixed_roundtrip
#print axioms o3.blue_direct
#print axioms o3.mixed_direct
