module

public import Library.Numerics.Burgers.Encoding
public import Library.Numerics.Burgers.Budget
public import Verified.Reflect.Command
public meta import Library.Numerics.Float64.Exp.Program
public meta import Library.Numerics.Float64.Trig.Program

@[expose] public section

namespace Library.Numerics.Burgers

open Library.Numerics.Bounds Library.Numerics.Interval Library.Numerics.Float64
  Library.Numerics.Float64.Trig in
verified_compile (exports := [burgersCheck, burgersCheckBudget])
  compiled := [absBits, finite, nextUpBits, nextDownBits, endpoint, outAdd, outSub, outMul, outDiv,
    outSqrt, fmin, fmax, make, point, join, add, sub, neg, extreme, mulEnd, mul, divEnd, divCore,
    div, Library.Numerics.Interval.sqrt, Library.Numerics.Interval.abs, clamp, outward2,
    kernelSin, kernelCos, remSmall, remMedium, mul64, clz64, window, mulTop, shiftTop, remLarge, remPio2, sinWith, cosWith, mid, reach, lipschitz, sinI,
    cosI, increasing, Exp.specialCase, Exp.expCore, Exp.expWith, expIWith,
    Library.Numerics.Polynomial.center, Library.Numerics.Heat.allFinite,
    Library.Numerics.Heat.gridI, Library.Numerics.Heat.hull, Library.Numerics.Heat.cellI, valid,
    dfac, tcoef, rowT, phase, ipow, termI, seriesI, residualI, residualXI, residualTI, cellBound,
    cellBounds, slabScan, initialSum, slabStep, slabLoop, burgersCheckWith, burgersCheck,
    budgetDimensions, budgetRows, budgetCost, burgersCheckBudgetWith, burgersCheckBudget]

end Library.Numerics.Burgers
