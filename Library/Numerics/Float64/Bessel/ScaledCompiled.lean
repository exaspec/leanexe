module

public import Library.Numerics.Float64.Bessel.Scaled
public import Verified.Reflect.Command
public meta import Library.Numerics.Float64.Log.Program
public meta import Library.Numerics.Float64.Bessel.Scaled

@[expose] public section

namespace Library.Numerics.Float64.Bessel

verified_compile (exports := [ynScaled]) scaledCompiled := [Trig.kernelSin, Trig.kernelCos, Trig.remSmall, Trig.remMedium,
 Trig.mul64, Trig.clz64, Trig.window, Trig.mulTop, Trig.shiftTop, Trig.remLarge, Trig.remPio2,
 Trig.sinWith, Trig.cosWith, Log.logNear1, Log.logCore, Log.logWith, entry, rangeOf, pAsym,
 qRatio, invsqrtpi, tpi, asym0, j0With, y0With, asym1, j1With, y1With, order,
 phaseSin, ynWith, ynScaledWith, ynScaled]

end Library.Numerics.Float64.Bessel
