module

public import Library.Numerics.Fourier.Fft.Program
public import Library.Numerics.Integration.Fourier.Program

@[expose] public section

/-!
Fourier coefficients from the radix-2 transform of samples.  The input is an array `xs` of `2N`
floats, `N = 2^m`, with the parts of the samples `x_j ≈ z(jL/N)` interleaved as the transform takes
them, the length `L`, the count `K` of modes on each side of 0, a bound `M₂` of `|z''|` on `[0, L]`,
and a bound `η` of the samples' errors.  The program runs the transform `fftWith`, encloses the
radius `L² M₂/(3N²) + η + (m (5/2^49) M + 2^-1000)/N` with the interval library, where `M` is the
mass `Σ |xs[i]|` of the input and the last term the transform's own error divided by `N`, and
returns for each mode `k = j - K`, `j < 2K + 1`, the intervals of `X_(k mod N)/N` widened by the
radius, in the layout of `Integration.Fourier.Coefficients`.  Status 3 means invalid input,
status 1 valid input that the transform rejected or whose intervals the library rejected, and
status 0 a result.
-/

namespace Library.Numerics.Fourier.Bridge

open Library.Numerics.Bounds Library.Numerics.Interval
open Library.Numerics.Fourier.Fft (levels fftWith)
open Library.Numerics.Integration.Fourier (Coefficients)

/-- Every float of `xs` is finite. -/
def samplesFinite (xs : Array Float) : Bool :=
  LeanExe.loop xs.size.toUInt64 true fun i ok => ok && finite xs[i.toNat]!

/-- The former name of `samplesFinite`, a reducible definition with the same body, kept for Lean
callers, so that `unfold allFinite` gives the loop as before.  Compiled programs list
`samplesFinite`, since `verified_compile` names its declarations by the last component and the
interval affine maps define their own `allFinite`. -/
@[reducible] def allFinite (xs : Array Float) : Bool :=
  LeanExe.loop xs.size.toUInt64 true fun i ok => ok && finite xs[i.toNat]!

theorem allFinite_eq : allFinite = samplesFinite := rfl

/-- The input check: `2N` floats with `N = 2^m`, all finite, a finite `L > 0`, finite `M₂ ≥ 0`
and `η ≥ 0`, and `K ≤ N / 2`. -/
def bridgeOk (xs : Array Float) (L : Float) (K : UInt64) (M2 eta : Float) : Bool :=
  let n := xs.size.toUInt64 / 2
  xs.size.toUInt64 == 2 * n && (1 : UInt64) <<< levels n == n && samplesFinite xs && finite L &&
    0.0 < L && finite M2 && 0.0 ≤ M2 && finite eta && 0.0 ≤ eta && K ≤ n / 2

/-- An interval of the mass `Σ |xs[i]|`. -/
def massI (xs : Array Float) : Interval :=
  LeanExe.loop xs.size.toUInt64 (point 0.0) fun i acc => add acc (point (Float.abs xs[i.toNat]!))

/-- `5 / 2^49`, the transform's rate of error per stage and unit of mass. -/
def fftRate : Float := Float.ofBits 0x3D04000000000000

/-- `2^-1000`, above the transform's absolute error `2^m / 2^1072` for `m ≤ 72`. -/
def fftTiny : Float := Float.ofBits 0x0170000000000000

/-- An interval of the radius `L² M₂/(3N²) + η + (m (5/2^49) M + 2^-1000)/N` for `N = n`. -/
def radiusI (xs : Array Float) (L M2 eta : Float) (n m : UInt64) : Interval :=
  let nf := point n.toFloat
  let aliasI := div (div (div (mul (mul (point L) (point L)) (point M2)) (point 3.0)) nf) nf
  let fftI := add (mul (mul (point m.toFloat) (point fftRate)) (massI xs)) (point fftTiny)
  add (add aliasI (point eta)) (div fftI nf)

/-- The position of the mode `j - K` in the transform of `n` values, `j - K` modulo `n`. -/
def slot (n K j : UInt64) : UInt64 := if j < K then n - K + j else j - K

/-- The interval `[-r, r]`. -/
def around (r : Float) : Interval := make (-r) r

/-- The coefficients of the modes `-K, ..., K` from the transform of the samples `xs`, with the
tables `inv` and `half` of `Trig` that the transform takes. -/
def fftCoeffsWith (inv half : Array UInt64) (xs : Array Float) (L : Float) (K : UInt64)
    (M2 eta : Float) : Coefficients :=
  if bridgeOk xs L K M2 eta then
    let n := xs.size.toUInt64 / 2
    let y := fftWith inv half xs
    let R := radiusI xs L M2 eta n (levels n)
    if y.size.toUInt64 == 2 * n && R.status == 0 then
      let w := around R.hi
      let nf := point n.toFloat
      let c := 2 * K + 1
      let re := LeanExe.build c fun j => add (div (point y[(2 * slot n K j).toNat]!) nf) w
      let im := LeanExe.build c fun j => add (div (point y[(2 * slot n K j + 1).toNat]!) nf) w
      if LeanExe.loop c true fun j ok =>
          ok && (re[j.toNat]!.status == 0 && im[j.toNat]!.status == 0) then
        ⟨0, LeanExe.build c fun j => re[j.toNat]!.lo, LeanExe.build c fun j => re[j.toNat]!.hi,
          LeanExe.build c fun j => im[j.toNat]!.lo, LeanExe.build c fun j => im[j.toNat]!.hi⟩
      else ⟨1, #[], #[], #[], #[]⟩
    else ⟨1, #[], #[], #[], #[]⟩
  else ⟨3, #[], #[], #[], #[]⟩

/-- `fftCoeffsWith` with the library's tables. -/
def fftCoeffs (xs : Array Float) (L : Float) (K : UInt64) (M2 eta : Float) : Coefficients :=
  fftCoeffsWith Library.Numerics.Float64.Trig.invPi Library.Numerics.Float64.Trig.halfPi xs L K
    M2 eta

end Library.Numerics.Fourier.Bridge
