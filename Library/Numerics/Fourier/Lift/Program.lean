module

public import Library.Numerics.Fourier.Bridge.Program
public import Library.Numerics.Fourier.Spectral.Program
public import Library.Numerics.Interval.Jets.Layer

@[expose] public section

/-!
The lifted forcing and the Fourier coefficients of its channels.  The forcing
`a(x) = sin 2πx + cos(4πx)/2` is the real part of the spectral sum of the modes `±1` and `±2` with
coefficients `∓i/2` and `1/4`, and `forcingJetWith` encloses it and its two derivatives on a cell
with `spectralJetWith`.  `liftJetWith` maps that jet through the lifting layer of the first 52
parameter words, `jetLayer` for the 8 tanh units and `jetAffine` for the 4×8 map, and returns the
jets of the 4 channels in the box format of `JetVec`.  `liftCoeffsWith` evaluates `liftJetWith` on
the cell of each node `j/N`, takes the lower end of each channel's value interval as the sample and
the largest outward bound of the widths as `η`, encloses the lifting estimate `M₂` of each channel
with outward interval sums, and calls the bridge's `fftCoeffsWith` with `L = 1`, `K = 16`, `M₂`,
and `η` on each channel.  The result holds the four channels' 33 modes `-16, …, 16` in
channel-major order.  Status 3 means invalid input, 1 a failed calculation, and 0 a result.
-/

namespace Library.Numerics.Fourier.Lift

open Library.Numerics.Bounds Library.Numerics.Interval Library.Numerics.Interval.Jets
open Library.Numerics.Fourier.Spectral (spectralJetWith)
open Library.Numerics.Fourier.Bridge (fftCoeffsWith)
open Library.Numerics.Integration.Fourier (Coefficients)

/-- The jet of the forcing on the cell `[a, b]`: the real part of `spectralJetWith` with period 1,
the multipliers 1, and the point coefficients `1/4`, `i/2`, 0, `-i/2`, and `1/4` of the modes
`-2, …, 2`.  Status 3 in every interval for a cell that is not finite with `a ≤ b`. -/
def forcingJetWith (inv half : Array UInt64) (a b : Float) : Jet2 :=
  (spectralJetWith inv half 1.0 a b #[1.0, 1.0, 1.0, 1.0, 1.0] #[0.0, 0.0, 0.0, 0.0, 0.0]
    #[0.25, 0.0, 0.0, 0.0, 0.25] #[0.25, 0.0, 0.0, 0.0, 0.25] #[0.0, 0.5, 0.0, -0.5, 0.0]
    #[0.0, 0.5, 0.0, -0.5, 0.0]).re

/-- At least 52 words, the first 52 finite. -/
def paramsOk (p : Array Float) : Bool :=
  52 ≤ p.size.toUInt64 && LeanExe.loop 52 true fun i ok => ok && finite p[i.toNat]!

/-- A cell of finite ends in order. -/
def cellOk (a b : Float) : Bool := finite a && finite b && a ≤ b

/-- The jets of the 4 channels of the lifted field on the cell `[a, b]`: the forcing's jet, the
layer `tanh(w a + d)` of the words `p[0..8)` and `p[8..16)` by `jetLayer`, and the affine map of the
4×8 words `p[16..48)` and the biases `p[48..52)` by `jetAffine`.  Status 3 for invalid parameters or
cell, 1 when the forcing's jet is not accepted or either map does not return status 0, and 0 with
the six arrays of 4 ends otherwise. -/
def liftJetWith (inv half : Array UInt64) (p : Array Float) (a b : Float) : JetVec :=
  if paramsOk p && cellOk a b then
    let F := forcingJetWith inv half a b
    if jetAccepted F then
      let H := jetLayer (LeanExe.build 8 fun i => p[i.toNat]!)
        (LeanExe.build 8 fun i => p[(i + 8).toNat]!) #[F.val.lo] #[F.val.hi] #[F.d1.lo]
        #[F.d1.hi] #[F.d2.lo] #[F.d2.hi] 8 1
      if H.status == 0 then
        let Z := jetAffine (LeanExe.build 32 fun i => p[(i + 16).toNat]!)
          (LeanExe.build 4 fun i => p[(i + 48).toNat]!) H.vlo H.vhi H.d1lo H.d1hi H.d2lo H.d2hi 4 8
        if Z.status == 0 then Z else ⟨1, #[], #[], #[], #[], #[], #[]⟩
      else ⟨1, #[], #[], #[], #[], #[], #[]⟩
    else ⟨1, #[], #[], #[], #[], #[], #[]⟩
  else ⟨3, #[], #[], #[], #[], #[], #[]⟩

/-- The samples of one node: a status, and for each channel the lower end of its value interval
and an outward upper bound of the interval's width. -/
structure NodeVal where
  status : UInt64
  lo0 : Float
  w0 : Float
  lo1 : Float
  w1 : Float
  lo2 : Float
  w2 : Float
  lo3 : Float
  w3 : Float
  deriving Inhabited

/-- The lower end of channel `c`'s value interval. -/
def NodeVal.low (v : NodeVal) (c : UInt64) : Float :=
  if c == 0 then v.lo0 else if c == 1 then v.lo1 else if c == 2 then v.lo2 else v.lo3

/-- The outward bound of channel `c`'s width. -/
def NodeVal.width (v : NodeVal) (c : UInt64) : Float :=
  if c == 0 then v.w0 else if c == 1 then v.w1 else if c == 2 then v.w2 else v.w3

/-- The interval of `hi - lo`, whose upper end bounds the width of `[lo, hi]` from above. -/
def widthI (lo hi : Float) : Interval := sub (point hi) (point lo)

/-- The node `j/N` as the interval of the quotient of the points `j` and `N`. -/
def nodeCell (N j : UInt64) : Interval := div (point j.toFloat) (point N.toFloat)

/-- The samples of node `j` of `N`: `liftJetWith` on the cell of `j/N`, the lower end of each
channel's value interval, and the upper end of `widthI` of the interval.  Status 1 when the cell,
the jets, or a width is not accepted. -/
def nodeVal (inv half : Array UInt64) (p : Array Float) (N j : UInt64) : NodeVal :=
  let X := nodeCell N j
  if X.status == 0 then
    let Z := liftJetWith inv half p X.lo X.hi
    if Z.status == 0 then
      let e0 := widthI Z.vlo[(0 : UInt64).toNat]! Z.vhi[(0 : UInt64).toNat]!
      let e1 := widthI Z.vlo[(1 : UInt64).toNat]! Z.vhi[(1 : UInt64).toNat]!
      let e2 := widthI Z.vlo[(2 : UInt64).toNat]! Z.vhi[(2 : UInt64).toNat]!
      let e3 := widthI Z.vlo[(3 : UInt64).toNat]! Z.vhi[(3 : UInt64).toNat]!
      if e0.status == 0 && e1.status == 0 && e2.status == 0 && e3.status == 0 then
        ⟨0, Z.vlo[(0 : UInt64).toNat]!, e0.hi, Z.vlo[(1 : UInt64).toNat]!, e1.hi,
          Z.vlo[(2 : UInt64).toNat]!, e2.hi, Z.vlo[(3 : UInt64).toNat]!, e3.hi⟩
      else ⟨1, 0.0, 0.0, 0.0, 0.0, 0.0, 0.0, 0.0, 0.0⟩
    else ⟨1, 0.0, 0.0, 0.0, 0.0, 0.0, 0.0, 0.0, 0.0⟩
  else ⟨1, 0.0, 0.0, 0.0, 0.0, 0.0, 0.0, 0.0, 0.0⟩

/-- Every node of `vals` has status 0. -/
def nodesOk (vals : Array NodeVal) (N : UInt64) : Bool :=
  LeanExe.loop N true fun j ok => ok && vals[j.toNat]!.status == 0

/-- The `2N` floats of channel `c`'s samples in the transform's interleaved layout: the lower end
of node `j` at `2j` and 0 at `2j + 1`. -/
def samplesOf (vals : Array NodeVal) (N c : UInt64) : Array Float :=
  LeanExe.build (2 * N) fun i => if i % 2 == 0 then vals[(i / 2).toNat]!.low c else 0.0

/-- The largest of channel `c`'s width bounds over the `N` nodes, and 0 for no node. -/
def etaOf (vals : Array NodeVal) (N c : UInt64) : Float :=
  LeanExe.loop N 0.0 fun j e =>
    let w := vals[j.toNat]!.width c
    if e < w then w else e

/-- An interval of channel `c`'s lifting estimate
`Σⱼ |p[16 + 8c + j]| (120 |p[j]| + 320 p[j]²)`, with outward-rounded sums and products. -/
def m2I (p : Array Float) (c : UInt64) : Interval :=
  LeanExe.loop 8 (point 0.0) fun j acc =>
    let w := point p[j.toNat]!
    add acc (mul (abs (point p[(16 + 8 * c + j).toNat]!))
      (add (mul (point 120.0) (abs w)) (mul (point 320.0) (sq w))))

/-- The coefficients of channel `c`: `fftCoeffsWith` on its samples with `L = 1`, `K = 16`, the
upper end of `m2I` as `M₂`, and `etaOf` as `η`, or status 1 when `m2I` is not accepted. -/
def channelCoeffs (inv half : Array UInt64) (p : Array Float) (vals : Array NodeVal)
    (N c : UInt64) : Coefficients :=
  let M := m2I p c
  if M.status == 0 then
    fftCoeffsWith inv half (samplesOf vals N c) 1.0 16 M.hi (etaOf vals N c)
  else ⟨1, #[], #[], #[], #[]⟩

/-- The 132 floats of four arrays of 33 in order. -/
def concat4 (a b c d : Array Float) : Array Float :=
  LeanExe.build 132 fun i =>
    if i < 33 then a[i.toNat]! else if i < 66 then b[(i - 33).toNat]!
    else if i < 99 then c[(i - 66).toNat]! else d[(i - 99).toNat]!

/-- `N` is a power of two from 32 to 65,536. -/
def validN (N : UInt64) : Bool :=
  N == 32 || N == 64 || N == 128 || N == 256 || N == 512 || N == 1024 || N == 2048 ||
    N == 4096 || N == 8192 || N == 16384 || N == 32768 || N == 65536

/-- The Fourier coefficients of the modes `-16, …, 16` of the 4 channels of the lifted field from
`N` nodes, channel-major: entry `33 c + i` holds the intervals of the mode `i - 16` of channel `c`.
Status 3 for invalid parameters or `N`, 1 when a node, an estimate `M₂`, or a channel's
`fftCoeffsWith` is not accepted, and 0 otherwise. -/
def liftCoeffsWith (inv half : Array UInt64) (p : Array Float) (N : UInt64) : Coefficients :=
  if paramsOk p && validN N then
    let vals := LeanExe.build N fun j => nodeVal inv half p N j
    if nodesOk vals N then
      let r0 := channelCoeffs inv half p vals N 0
      let r1 := channelCoeffs inv half p vals N 1
      let r2 := channelCoeffs inv half p vals N 2
      let r3 := channelCoeffs inv half p vals N 3
      if r0.status == 0 && r1.status == 0 && r2.status == 0 && r3.status == 0 then
        ⟨0, concat4 r0.relo r1.relo r2.relo r3.relo, concat4 r0.rehi r1.rehi r2.rehi r3.rehi,
          concat4 r0.imlo r1.imlo r2.imlo r3.imlo, concat4 r0.imhi r1.imhi r2.imhi r3.imhi⟩
      else ⟨1, #[], #[], #[], #[]⟩
    else ⟨1, #[], #[], #[], #[]⟩
  else ⟨3, #[], #[], #[], #[]⟩

/-- `forcingJetWith` with the library's tables. -/
def forcingJet (a b : Float) : Jet2 :=
  forcingJetWith Library.Numerics.Float64.Trig.invPi Library.Numerics.Float64.Trig.halfPi a b

/-- `liftJetWith` with the library's tables. -/
def liftJet (p : Array Float) (a b : Float) : JetVec :=
  liftJetWith Library.Numerics.Float64.Trig.invPi Library.Numerics.Float64.Trig.halfPi p a b

/-- `liftCoeffsWith` with the library's tables. -/
def liftCoeffs (p : Array Float) (N : UInt64) : Coefficients :=
  liftCoeffsWith Library.Numerics.Float64.Trig.invPi Library.Numerics.Float64.Trig.halfPi p N

end Library.Numerics.Fourier.Lift
