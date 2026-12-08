module

public import Library.Numerics.LinearAlgebra.Interval.Program
public import Library.Numerics.Interval.Encoding
public import Verified.Reflect.Command

@[expose] public section

namespace Library.Numerics.LinearAlgebra.Interval

open Library.Numerics.Bounds Library.Numerics.Interval in
verified_compile (exports := [intervalDot])
  compiled := [absBits, finite, nextUpBits, nextDownBits, endpoint, outAdd, outMul, join, add,
    validDot, dotTerm, intervalDot]

end Library.Numerics.LinearAlgebra.Interval
