module

public import Library.Numerics.LinearAlgebra.Inflated.Program
public import Library.Numerics.Interval.Encoding
public import Verified.Reflect.Command

@[expose] public section

namespace Library.Numerics.LinearAlgebra.Inflated

open Library.Numerics.Bounds Library.Numerics.Interval
  Library.Numerics.LinearAlgebra.Interval in
verified_compile (exports := [dotEnclosure])
  compiled := [absBits, finite, nextUpBits, nextDownBits, endpoint, outAdd, outSub, outMul, outDiv,
    fmax, join, validDot, selEnd, selDot, magTerm, magBound, budget, dotEnclosure]

end Library.Numerics.LinearAlgebra.Inflated
