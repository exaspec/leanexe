module

public import Library.Numerics.LinearAlgebra.Inflated.MidRad.Encoding
public import Verified.Reflect.Command

@[expose] public section

namespace Library.Numerics.LinearAlgebra.Inflated.MidRad

open Library.Numerics.Bounds Library.Numerics.Interval Library.Numerics.LinearAlgebra.Inflated
  Library.Numerics.LinearAlgebra.Inflated.MatMul Library.Numerics.LinearAlgebra.Interval.Affine in
verified_compile (exports := [midRadMul])
  compiled := [absBits, finite, nextUpBits, nextDownBits, endpoint, outAdd, outSub, outMul, outDiv,
    fmax, join, validBox, selEnd, magTerm, budget, selDotCol, magBoundCol, midOf, radOf, midArr,
    radArr, radTerm, radCol, mrEntry, validMR, collectMR, midRadMul]

end Library.Numerics.LinearAlgebra.Inflated.MidRad
