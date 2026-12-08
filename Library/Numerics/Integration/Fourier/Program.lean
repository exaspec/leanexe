module

public import Library.Numerics.Integration.Program
public import Library.Numerics.Interval.Functions

@[expose] public section

/-!
Validated Fourier coefficients on `[0, L]` with the normalization
`ẑₖ = (1/L) ∫₀ᴸ z(s) exp(-2πiks/L) ds`, whose real part is `(1/L) ∫ z(s) cos(ωs) ds` and imaginary
part `-(1/L) ∫ z(s) sin(ωs) ds` for `ω = 2πk/L`.  The input is a mesh `xs` of `[0, L]` with an
interval `[zlo[i], zhi[i]]` of `z` on each cell, as the panel integrator `integratePanels` takes
it.  An interval of `ω` comes from 2, the interval `piI` of π, and the integer `k`, whose
conversion to binary64 is exact for `|k| ≤ 2^53`, divided by `L`.  On cell `i` the product of `ω`'s
interval and the cell `[xs[i], xs[i+1]]` is an interval of `ωs`, the library's `cosI` and `sinI`
give intervals of `cos(ωs)` and `sin(ωs)`, and their products with the cell's interval of `z` are
intervals of the integrands, which `integratePanels` integrates.  The results are intervals of the
library with status 0 when accepted, 1 when an interval is rejected or a value leaves the finite
range, and 3 for invalid input.
-/

namespace Library.Numerics.Integration.Fourier

open Library.Numerics.Bounds Library.Numerics.Interval Library.Numerics.Float64

/-- Whether `|k| ≤ 2^53`, the range in which `k.toFloat` is the value of `k`. -/
def modeOk (k : Int64) : Bool := -9007199254740992 ≤ k && k ≤ 9007199254740992

/-- An interval of the angular frequency `2πk/L`: the product of 2, the interval of π, and the
interval of `k`, divided by the point `L`. -/
def frequency (L : Float) (k : Int64) : Interval :=
  div (mul (mul (point 2.0) piI) (ofInt k)) (point L)

/-- An interval of `z(s) cos(ωs)` for `z(s)` in `[zl, zh]`, `ω` in `w`, and `s` in `[x, y]`. -/
def cellCos (inv half : Array UInt64) (w : Interval) (zl zh x y : Float) : Interval :=
  mul ⟨0, zl, zh⟩ (cosI inv half (mul w ⟨0, x, y⟩))

/-- An interval of `z(s) sin(ωs)` for `z(s)` in `[zl, zh]`, `ω` in `w`, and `s` in `[x, y]`. -/
def cellSin (inv half : Array UInt64) (w : Interval) (zl zh x y : Float) : Interval :=
  mul ⟨0, zl, zh⟩ (sinI inv half (mul w ⟨0, x, y⟩))

/-- Whether the first `n` intervals of `cells` are accepted. -/
def allAccepted (cells : Array Interval) (n : UInt64) : Bool :=
  LeanExe.loop n true fun i ok => ok && cells[i.toNat]!.status == 0

/-- `integratePanels` on the mesh `xs` of `[0, L]` with the intervals `cells` of the integrand on
its `n` cells, divided by the point `L`. -/
def mean (xs : Array Float) (cells : Array Interval) (n : UInt64) (L : Float) : Interval :=
  div (integratePanels xs (LeanExe.build n fun i => cells[i.toNat]!.lo)
    (LeanExe.build n fun i => cells[i.toNat]!.hi) 0.0 L) (point L)

/-- Intervals of the real and imaginary parts of the coefficient of mode `k`, both with status 0,
or both with status 1 when an interval of an integrand on a cell or a mean is rejected. -/
def modeCoeff (inv half : Array UInt64) (xs zlo zhi : Array Float) (L : Float) (k : Int64) :
    Interval × Interval :=
  let n := zlo.size.toUInt64
  let w := frequency L k
  let c := LeanExe.build n fun i =>
    cellCos inv half w zlo[i.toNat]! zhi[i.toNat]! xs[i.toNat]! xs[(i + 1).toNat]!
  let s := LeanExe.build n fun i =>
    cellSin inv half w zlo[i.toNat]! zhi[i.toNat]! xs[i.toNat]! xs[(i + 1).toNat]!
  let re := mean xs c n L
  let im := neg (mean xs s n L)
  if allAccepted c n && allAccepted s n && re.status == 0 && im.status == 0 then (re, im)
  else (⟨1, 0.0, 0.0⟩, ⟨1, 0.0, 0.0⟩)

/-- Whether `L > 0` and `xs` is a mesh of `[0, L]` with a finite, ordered interval
`[zlo[i], zhi[i]]` for each cell, as `validMesh` checks. -/
def validInput (xs zlo zhi : Array Float) (L : Float) : Bool :=
  0.0 < L && validMesh xs zlo zhi 0.0 L

/-- Intervals of the real and the imaginary part of `ẑₖ` for every `z` that is integrable on
`[0, L]` and lies in `[zlo[i], zhi[i]]` on each cell of positive length of the mesh `xs`, or status
3 in both for invalid input or `|k| > 2^53`. -/
def fourierCoeffWith (inv half : Array UInt64) (xs zlo zhi : Array Float) (L : Float)
    (k : Int64) : Interval × Interval :=
  if validInput xs zlo zhi L && modeOk k then modeCoeff inv half xs zlo zhi L k
  else (⟨3, 0.0, 0.0⟩, ⟨3, 0.0, 0.0⟩)

def fourierCoeff (xs zlo zhi : Array Float) (L : Float) (k : Int64) : Interval × Interval :=
  fourierCoeffWith Trig.invPi Trig.halfPi xs zlo zhi L k

/-- The intervals of the coefficients of the modes `-K, ..., K`: entry `j` of each array belongs to
the mode `j - K`, and `[relo[j], rehi[j]]` holds its real part and `[imlo[j], imhi[j]]` its
imaginary part. -/
structure Coefficients where
  status : UInt64
  relo : Array Float
  rehi : Array Float
  imlo : Array Float
  imhi : Array Float
  deriving Inhabited

/-- The coefficients of the modes `-K, ..., K` with status 0 when every mode is accepted, status 1
with empty arrays when a mode is rejected, and status 3 with empty arrays for invalid input or
`K > 2^53`. -/
def fourierCoeffsWith (inv half : Array UInt64) (xs zlo zhi : Array Float) (L : Float)
    (K : UInt64) : Coefficients :=
  if validInput xs zlo zhi L && K ≤ 9007199254740992 then
    let m := 2 * K + 1
    let cs := LeanExe.build m fun j => modeCoeff inv half xs zlo zhi L (j.toInt64 - K.toInt64)
    if LeanExe.loop m true fun j ok =>
        ok && (cs[j.toNat]!.1.status == 0 && cs[j.toNat]!.2.status == 0) then
      ⟨0, LeanExe.build m fun j => cs[j.toNat]!.1.lo, LeanExe.build m fun j => cs[j.toNat]!.1.hi,
        LeanExe.build m fun j => cs[j.toNat]!.2.lo, LeanExe.build m fun j => cs[j.toNat]!.2.hi⟩
    else ⟨1, #[], #[], #[], #[]⟩
  else ⟨3, #[], #[], #[], #[]⟩

def fourierCoeffs (xs zlo zhi : Array Float) (L : Float) (K : UInt64) : Coefficients :=
  fourierCoeffsWith Trig.invPi Trig.halfPi xs zlo zhi L K

end Library.Numerics.Integration.Fourier
