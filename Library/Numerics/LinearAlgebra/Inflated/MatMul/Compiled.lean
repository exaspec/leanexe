module

public import Library.Numerics.LinearAlgebra.Inflated.MatMul.Encoding
public import Verified.Reflect.Command

@[expose] public section

namespace Library.Numerics.LinearAlgebra.Inflated.MatMul

open Library.Numerics.Bounds Library.Numerics.Interval Library.Numerics.LinearAlgebra.Inflated
  Library.Numerics.LinearAlgebra.Interval.Affine in
verified_compile (exports := [intervalMatMul])
  compiled := [absBits, finite, nextUpBits, nextDownBits, endpoint, outAdd, outSub, outMul, outDiv,
    fmax, join, allFinite, validBox, selEnd, magTerm, budget, selDotCol, magBoundCol, entry,
    validProd, collectMat, intervalMatMul]

end Library.Numerics.LinearAlgebra.Inflated.MatMul
