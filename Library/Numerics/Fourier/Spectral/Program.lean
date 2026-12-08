module

public import Library.Numerics.Interval.Functions
public import Library.Numerics.Interval.Jets.Program
public import LeanExe.Dialect.Loop

@[expose] public section

/-!
A certified finite spectral sum and its first two derivatives.  For a period `L > 0`, modes
`k = -K, …, K`, multipliers `R_k`, and intervals of the real and imaginary parts of coefficients
`ζ_k`, the program encloses, on a cell `[a, b]`, the real and imaginary parts of
`S(x) = Σ_k R_k ζ_k e^(2πikx/L)` and of its derivatives `S'` and `S''`, whose terms have the factors
`(2πik/L)^m`.  With `ω_k = 2πk/L` and `R_k ζ_k e^(iω_k x) = u_k + i v_k`, the factor `iω_k` maps
`u_k + i v_k` to `-ω_k v_k + i ω_k u_k` and the factor `(iω_k)² = -ω_k²` to `-ω_k² u_k - i ω_k² v_k`.
The program computes `ω_k` from the interval `piI` of `π`, the angle `ω_k x` on the cell, `cos` and
`sin` on it with `cosI` and `sinI`, and every product and sum with the outward-rounded interval
arithmetic of `Library.Numerics.Interval`.  It returns two jets of
`Library.Numerics.Interval.Jets`, the real part and the imaginary part: each interval has status 0
when it is accepted and 1 when the interval library rejects it, as after an overflow, and every
interval has status 3 for invalid input.
-/

namespace Library.Numerics.Fourier.Spectral

open Library.Numerics.Bounds Library.Numerics.Interval Library.Numerics.Interval.Jets

/-- The jets of the real part and of the imaginary part of a spectral sum. -/
structure SpectralJet where
  re : Jet2
  im : Jet2
  deriving Inhabited

/-- Valid input: a finite period `L` above 0, a cell `[a, b]` of finite ends in order, and six
arrays of one odd length `2 K + 1`, the parts of the multipliers finite and the ends of the
coefficient intervals finite and in order. -/
def validSpectral (L a b : Float) (rre rim zrl zrh zil zih : Array Float) : Bool :=
  let n := rre.size.toUInt64
  if finite L && 0.0 < L && finite a && finite b && a ≤ b && n % 2 == 1 &&
      rim.size.toUInt64 == n && zrl.size.toUInt64 == n && zrh.size.toUInt64 == n &&
      zil.size.toUInt64 == n && zih.size.toUInt64 == n then
    LeanExe.loop n true fun j ok =>
      ok && (finite rre[j.toNat]! && finite rim[j.toNat]! && finite zrl[j.toNat]! &&
        finite zrh[j.toNat]! && zrl[j.toNat]! ≤ zrh[j.toNat]! && finite zil[j.toNat]! &&
        finite zih[j.toNat]! && zil[j.toNat]! ≤ zih[j.toNat]!)
  else false

/-- An interval of `ω = 2πk/L` for the mode `k = j - K`. -/
def omega (L : Float) (j K : UInt64) : Interval :=
  div (mul (add piI piI) (sub (point j.toFloat) (point K.toFloat))) (point L)

/-- The terms of mode `j`, added to the jets `s`: with `w` the interval of `ω`, `c` and `sn` those of
`cos` and `sin` of `ω x` on the cell `X`, `p + i q` the product of the multiplier and the
coefficient, `u = p c - q sn` and `v = p sn + q c`, the real jet gains `u`, `-w v`, and `-w² u`, and
the imaginary jet `v`, `w u`, and `-w² v`. -/
def modeStep (inv half : Array UInt64) (L : Float) (X : Interval) (K : UInt64)
    (rre rim zrl zrh zil zih : Array Float) (j : UInt64) (s : SpectralJet) : SpectralJet :=
  let w := omega L j K
  let t := mul w X
  let c := cosI inv half t
  let sn := sinI inv half t
  let pr := point rre[j.toNat]!
  let pi := point rim[j.toNat]!
  let zr : Interval := ⟨0, zrl[j.toNat]!, zrh[j.toNat]!⟩
  let zi : Interval := ⟨0, zil[j.toNat]!, zih[j.toNat]!⟩
  let p := sub (mul pr zr) (mul pi zi)
  let q := add (mul pr zi) (mul pi zr)
  let u := sub (mul p c) (mul q sn)
  let v := add (mul p sn) (mul q c)
  let w2 := sq w
  ⟨⟨add s.re.val u, sub s.re.d1 (mul w v), sub s.re.d2 (mul w2 u)⟩,
    ⟨add s.im.val v, add s.im.d1 (mul w u), sub s.im.d2 (mul w2 v)⟩⟩

/-- The jets of the sum with no terms: the point 0 in every interval. -/
def zeroSpectral : SpectralJet :=
  ⟨⟨⟨0, 0.0, 0.0⟩, ⟨0, 0.0, 0.0⟩, ⟨0, 0.0, 0.0⟩⟩, ⟨⟨0, 0.0, 0.0⟩, ⟨0, 0.0, 0.0⟩, ⟨0, 0.0, 0.0⟩⟩⟩

/-- The jets of the real and imaginary parts of the spectral sum on the cell `[a, b]`, the modes
added in the order of their indices, or `invalidJet` in both for invalid input. -/
def spectralJetWith (inv half : Array UInt64) (L a b : Float)
    (rre rim zrl zrh zil zih : Array Float) : SpectralJet :=
  if validSpectral L a b rre rim zrl zrh zil zih then
    let X : Interval := ⟨0, a, b⟩
    LeanExe.loop rre.size.toUInt64 zeroSpectral fun j s =>
      modeStep inv half L X (rre.size.toUInt64 / 2) rre rim zrl zrh zil zih j s
  else ⟨invalidJet, invalidJet⟩

def spectralJet (L a b : Float) (rre rim zrl zrh zil zih : Array Float) : SpectralJet :=
  spectralJetWith Library.Numerics.Float64.Trig.invPi Library.Numerics.Float64.Trig.halfPi L a b
    rre rim zrl zrh zil zih

end Library.Numerics.Fourier.Spectral
