module

public import Library.Numerics.LinearAlgebra.Interval.Channel.Program
public import Library.Numerics.LinearAlgebra.Interval.Affine.Encoding
public import Verified.Reflect.Command

@[expose] public section

namespace Library.Numerics.LinearAlgebra.Interval.Channel

open Library.Numerics.Bounds Library.Numerics.Interval Library.Numerics.LinearAlgebra.Interval
open Library.Numerics.LinearAlgebra.Interval.Affine in
verified_compile (exports := [channelMatVec, channelAffine])
  compiled := [absBits, finite, nextUpBits, nextDownBits, endpoint, outAdd, outMul, join, add, point,
    dotTerm, colDot, allFinite, validBox, validChannel, validBatch, collect, channelMatVec,
    channelAffine]

end Library.Numerics.LinearAlgebra.Interval.Channel
