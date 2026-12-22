module

public import Demos.ATC.Operator
public import Verified.Reflect.Command
public import Verified.Wasi.ReflectValidity
public meta import Verified.Wasi.ReflectValidity

@[expose] public section

namespace Demos.ATC.Operator

verified_compile (exports := [staffing, training, curriculum, communications, specialties,
      trainingRecord, delegation, mainCone, supplement, patternMarkers]) compiled :=
  [staffing, training, curriculum, communications, specialties, trainingRecord, delegation,
      mainCone, supplement, patternMarkers]

run_cmd _root_.Verified.Wasi.Reflect.emitValidity `compiled ``Demos.ATC.Operator.compiled.module

end Demos.ATC.Operator
