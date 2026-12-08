module

public import Library.Numerics.Interval.Cells.Program
public import Library.Numerics.Interval.Cells.Encoding
public import Verified.Reflect.Command

@[expose] public section

namespace Library.Numerics.Interval.Cells

open Library.Numerics.Bounds Library.Numerics.Interval in
verified_compile (exports := [cellBounds, regionBound, slope, spread])
  compiled := [absBits, finite, nextUpBits, nextDownBits, endpoint, outAdd, outSub, outMul, fmin,
    fmax, cellOk, valid, part, cell, cellBounds, used, merge, regionBound, slope, width, widest,
    spread]

end Library.Numerics.Interval.Cells
