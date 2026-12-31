import TestSupport.FftExtended.PlanRound
import Verified.Memory.Optimized
import Verified.Wasi.ReflectValidity

open Verified.Memory
open Library.Numerics.Fourier.Fft

set_option maxRecDepth 100000
set_option maxHeartbeats 20000000

optimized_file o3 Library.Numerics.Fourier.Fft.Extended.compiled.module aggressive "plans.wasm"
run_cmd Verified.Wasi.Reflect.emitValidity `o3 ``o3.module

theorem o3.runs : Extended.PlanCalls o3.bytes := Extended.runs o3.file

theorem o3.accurate : Extended.PlanAccuracy o3.bytes := Extended.accurate o3.file

theorem o3.session : Held.Session o3.bytes := Held.session o3.file

theorem o3.groupedDirect : Extended.GroupedDirect o3.bytes := Extended.groupedDirect o3.file

theorem o3.planDirect : Held.PlanDirect o3.bytes := Held.planDirect o3.file

#print axioms o3.validity
#print axioms o3.file
#print axioms o3.runs
#print axioms o3.accurate
#print axioms o3.session
#print axioms o3.groupedDirect
#print axioms o3.planDirect
