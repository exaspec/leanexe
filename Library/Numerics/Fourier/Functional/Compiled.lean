module

public import Library.Numerics.Fourier.Functional.Encoding
public import Verified.Reflect.Command
public import Verified.Wasi.ReflectValidity

@[expose] public section

namespace Library.Numerics.Fourier.Functional

open Library.Numerics.Bounds Library.Numerics.Interval in
verified_compile (exports := [layerFunctional])
  compiled := [absBits, finite, nextUpBits, nextDownBits, endpoint, outAdd, outSub, outMul, fmin,
    fmax, point, join, add, sub, extreme, mulEnd, mul, Library.Numerics.Interval.abs, make, valid,
    coeffP, coeffQ0, coeffQ1, coeffQ2, halfWidth, centerWith, magnitudes, spread, core,
    layerFunctional]

run_cmd Verified.Wasi.Reflect.emitValidity `compiled ``Library.Numerics.Fourier.Functional.compiled.module

end Library.Numerics.Fourier.Functional
