module

public import Library.Numerics.Poisson.Comparison.Program
public import Library.Numerics.Poisson.Comparison.Encoding
public import Verified.Reflect.Command

@[expose] public section

namespace Library.Numerics.Poisson.Comparison

open Library.Numerics.Bounds Library.Numerics.Interval in
verified_compile (exports := [poissonCompare])
  compiled := [absBits, finite, nextUpBits, nextDownBits, endpoint, outAdd, outSub, outMul, outDiv,
    fmin, fmax, point, join, add, sub, extreme, mulEnd, mul, divEnd, divCore, div,
    comparisonFinite, ordered, sizesOk, inputOk, gridFactor, secondDiff, rightSide, nodeTest,
    nodesTest, nodalWord, residualWord, boundWord, within, poissonCompare]

end Library.Numerics.Poisson.Comparison
