module

public import Library.Numerics.LinearAlgebra.TanhNet.Encoding
public import Verified.Reflect.Command

@[expose] public section

namespace Library.Numerics.LinearAlgebra.TanhNet

open Library.Numerics.Bounds Library.Numerics.Interval Library.Numerics.LinearAlgebra.Interval
  Library.Numerics.LinearAlgebra.Interval.Affine
  Library.Numerics.LinearAlgebra.Inflated Library.Numerics.LinearAlgebra.Inflated.Affine
  Library.Numerics.LinearAlgebra.Inflated.MatMul Library.Numerics.LinearAlgebra.Inflated.MidRad
  Library.Numerics.Interval.Jets in
verified_compile (exports := [netOutward, netInflated, netMidRad])
  compiled := [absBits, finite, nextUpBits, nextDownBits, endpoint, outAdd, outSub, outMul, outDiv,
    fmin, fmax, join, add, point, dotTerm, rowDot, allFinite, validBox, validMatVec, validAffine,
    collect, intervalMatVec, intervalAffine, selEnd, selDotAt, magTerm, magBoundAt, budget,
    rowEnclosure, intervalAffineInflated, selDotCol, magBoundCol, midOf, radOf, midArr, radArr,
    radTerm, radCol, mrEntry, validMR, collectMR, midRadMul, outward2, outward4,
    Library.Numerics.Float64.Tanh.expm1Kernel, Library.Numerics.Float64.Tanh.expm1,
    Library.Numerics.Float64.Tanh.tanh, increasing4, tanhI, clamp, tanhVal, layerW, layerB, copyArr, tanhBox,
    stepOutward, stepInflated, stepMidRad, validNet, netOutward, netInflated, netMidRad]

end Library.Numerics.LinearAlgebra.TanhNet
