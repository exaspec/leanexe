import TestSupport.FftExtended.AxesInverse
import Verified.Memory.Optimized
import Verified.Wasi.ReflectValidity

open Verified.Memory
open Library.Numerics.Fourier.Fft

set_option maxRecDepth 100000
set_option maxHeartbeats 20000000

optimized_file o3 Library.Numerics.Fourier.Fft.Extended.axes.module aggressive "rectangle.wasm"
run_cmd Verified.Wasi.Reflect.emitValidity `o3 ``o3.module

theorem o3.rectangleRuns : Extended.RectangleCalls o3.bytes := Extended.rectangleRuns o3.file

theorem o3.rectangleCorrect : Extended.RectangleAccuracy o3.bytes := Extended.rectangleCorrect o3.file

theorem o3.inverseAccurate : Extended.RectangleInverse o3.bytes := Extended.inverseAccurate o3.file

theorem o3.rectangleDirect : Extended.RectangleDirect o3.bytes := Extended.rectangleDirect o3.file

#print axioms o3.validity
#print axioms o3.file
#print axioms o3.rectangleRuns
#print axioms o3.rectangleCorrect
#print axioms o3.inverseAccurate
#print axioms o3.rectangleDirect
