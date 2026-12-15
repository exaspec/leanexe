module

public import TestSupport.Numerics.FunctionCases
public import Library.Numerics.Float64.Bessel.Scaled

@[expose] public section

open TestSupport.Host TestSupport.Numerics.FunctionCases Library.Numerics.Float64

namespace TestSupport.Numerics.BesselCases

def scalar (name : String) (args : List String) (x : Float) : IO Unit :=
  line "bessel" name "f64" args (toString x.toBits)

def floats (name : String) (args : List String) (r : Float × Float) : IO Unit :=
  line "bessel" name "list:f64,f64" args s!"{r.1.toBits} {r.2.toBits}"

def limbs (name : String) (args : List UInt64) (r : UInt64 × UInt64) : IO Unit :=
  line "bessel" name "list:i64,i64" (args.map u) s!"{r.1} {r.2}"

def reduction (name : String) (args : List String) (r : UInt64 × Float × Float) : IO Unit :=
  line "bessel" name "list:i64,f64,f64" args s!"{r.1} {r.2.1.toBits} {r.2.2.toBits}"

/-- Exercise the helper exports directly, using the same tables as the public entry points.
Include carries between limbs, shifts at word boundaries and cancellation near π/2. -/
def helpers : IO Unit := do
  let inv := Trig.invPi
  let half := Trig.halfPi
  let trig := [arrU inv.toList, arrU half.toList]
  let logs := [arrU Log.logTable.toList, arrU Log.logTable2.toList]
  let j0 := arrU Bessel.j0Table.toList
  let j1 := arrU Bessel.j1Table.toList
  for x in [(-0.625 : Float), 0.375] do
    let y := Float.ofBits 0x3c80000000000000
    scalar "kernelSin" [fl x, fl y, u 1] (Trig.kernelSin x y true)
    scalar "kernelSin" [fl x, fl 0, u 0] (Trig.kernelSin x 0 false)
    scalar "kernelCos" [fl x, fl y] (Trig.kernelCos x y)
  for (x, k) in [((1.25 : Float), (1.0 : Float)), (6.0, 4.0)] do
    floats "remSmall" [fl x, fl k] (Trig.remSmall x k)
  for x in [(1.5707963267948966 : Float), 12345.0] do
    let ix := x.toBits >>> 32
    reduction "remMedium" [fl x, u ix] (Trig.remMedium x ix)
  for w in [(0 : UInt64), 1, 0x80000000, maxU] do
    line "bessel" "clz64" "i64" [u w] (toString (Trig.clz64 w))
    limbs "mul64" [w, maxU] (Trig.mul64 w maxU)
    limbs "mulTop" [maxU, w, w, maxU] (Trig.mulTop maxU w w maxU)
  for k in [(0 : UInt64), 1, 63, 64, 65, 127, 128, 191] do
    limbs "shiftTop" [maxU, 2, 3, k] (Trig.shiftTop maxU 2 3 k)
    let s := k % 64
    let d := k / 64
    line "bessel" "window" "i64" [arrU inv.toList, u d, u s] (toString (Trig.window inv d s))
  for x in [(1.25 : Float), 12345.0, 1e100, 1e300] do
    let args := trig ++ [fl x]
    if x > 1e7 then
      reduction "remLarge" args (Trig.remLarge inv half x)
    reduction "remPio2" args (Trig.remPio2 inv half x)
    scalar "sinWith" args (Trig.sinWith inv half x)
    scalar "cosWith" args (Trig.cosWith inv half x)
  for x in [(0.99 : Float), 1.01] do
    scalar "logNear1" [fl x] (Log.logNear1 x)
  for x in [(0.25 : Float), 13.0] do
    scalar "logCore" (logs ++ [u x.toBits]) (Log.logCore Log.logTable Log.logTable2 x.toBits)
    scalar "logWith" (logs ++ [fl x]) (Log.logWith Log.logTable Log.logTable2 x)
  scalar "invsqrtpi" [] Bessel.invsqrtpi
  scalar "tpi" [] Bessel.tpi
  for x in [(2.0 : Float), 3.0, 5.0, 8.0] do
    let ix := x.toBits >>> 32
    let r := Bessel.rangeOf ix
    line "bessel" "rangeOf" "i64" [u ix] (toString r)
    scalar "entry" [j0, u (11 * r)] (Bessel.entry Bessel.j0Table (11 * r))
    scalar "pAsym" [j0, fl x] (Bessel.pAsym Bessel.j0Table x)
    scalar "qRatio" [j1, fl x] (Bessel.qRatio Bessel.j1Table x)
    floats "asym0" (trig ++ [u ix, fl x]) (Bessel.asym0 inv half ix x)
    floats "asym1" (trig ++ [u ix, fl x]) (Bessel.asym1 inv half ix x)
    scalar "phaseCos" [u r, fl 0.6, fl 0.8] (Bessel.phaseCos r 0.6 0.8)
    scalar "phaseSin" [u r, fl 0.6, fl 0.8] (Bessel.phaseSin r 0.6 0.8)
  for w in [(0 : UInt64), 0x7fffffff, 0x80000000, 0x1ffffff55] do
    let (n, neg) := Bessel.order w
    line "bessel" "order" "list:i64,i64" [u w] s!"{n} {if neg then 1 else 0}"
  for x in [(0.5 : Float), 3.0] do
    scalar "j0With" (trig ++ [j0, fl x]) (Bessel.j0 x)
    scalar "j1With" (trig ++ [j1, fl x]) (Bessel.j1 x)
    scalar "y0With" (trig ++ logs ++ [j0, fl x]) (Bessel.y0 x)
    scalar "y1With" (trig ++ logs ++ [j1, fl x]) (Bessel.y1 x)
    let args := trig ++ logs ++ [j0, j1, u 5, fl x]
    scalar "jnBackward" args (Bessel.jn 5 x)
    scalar "jnWith" args (Bessel.jn 5 x)
    scalar "ynWith" args (Bessel.yn 5 x)

end TestSupport.Numerics.BesselCases

/-- Keep the original module and the opt-in scaled module on the same order and input words. -/
def main : IO Unit := do
  TestSupport.Numerics.BesselCases.helpers
  for (name, f) in [("j0", Bessel.j0), ("j1", Bessel.j1), ("y0", Bessel.y0), ("y1", Bessel.y1)] do
    unary "bessel" name f (specials ++ [2.404825557695773, 3.8317, 0.8935769662791675] ++
      sweep 0.1 1.7 30)
  for n in [(0 : UInt64), 1, 2, 5, 40] do
    for x in [0.0, -0.0, 0.5, -2.0, 3.0, 50.0, 1e300, inf, nan] do
      line "bessel" "jn" "f64" [u n, fl x] s!"{(Bessel.jn n x).toBits}"
      line "bessel" "yn" "f64" [u n, fl x] s!"{(Bessel.yn n x).toBits}"
      line "besselscaled" "ynScaled" "f64" [u n, fl x] s!"{(Bessel.ynScaled n x).toBits}"
  for n in [(171 : UInt64), 0xFFFFFF55] do
    for w in [(0x3FFF324AE2682CFC : UInt64), 0x3FFF324AE2682CFD, 0x3FFF324AE2682CFE] do
      let x := Float.ofBits w
      line "bessel" "yn" "f64" [u n, fl x] s!"{(Bessel.yn n x).toBits}"
      line "besselscaled" "ynScaled" "f64" [u n, fl x] s!"{(Bessel.ynScaled n x).toBits}"
  line "bessel" "jn" "f64" [u 10, fl 10.0] s!"{(Bessel.jn 10 10.0).toBits}"
  line "bessel" "yn" "f64" [u 10, fl 10.0] s!"{(Bessel.yn 10 10.0).toBits}"
  line "besselscaled" "ynScaled" "f64" [u 10, fl 10.0] s!"{(Bessel.ynScaled 10 10.0).toBits}"
  -- Genuine overflow, an earlier infinite term, signed low words and high bits of the order.
  for n in [(2 : UInt64), 171, 0xFFFFFF55, 0x1000000AB, 0x80000000] do
    for x in [1e-300, 0.5, Float.ofBits 0x3FFF324AE2682CFD] do
      line "besselscaled" "ynScaled" "f64" [u n, fl x] s!"{(Bessel.ynScaled n x).toBits}"
