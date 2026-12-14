module

public import TestSupport.Numerics.FunctionCases
public import Library.Numerics.Float64.Bessel.Scaled

@[expose] public section

open TestSupport.Host TestSupport.Numerics.FunctionCases Library.Numerics.Float64

/-- Keep the original module and the opt-in scaled module on the same order and input words. -/
def main : IO Unit := do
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
