module

public import Library.Numerics.Fourier.Lift.Program
public import Library.Numerics.Fourier.Lift.Real
public import Library.Numerics.Fourier.Bridge.Spec
public import Library.Numerics.Interval.Jets.Spec

@[expose] public section

/-!
The specification of the lifted forcing's jets and coefficients.  The parameters are valid when the
vector holds at least 52 words and the first 52 are finite (`ValidParams`); a cell when its ends are
finite and in order (`ValidCell`); and `N` when it is `2^m` with `5 ≤ m ≤ 16`, the powers of two
from 32 to 65,536 (`ValidN`).  `field p c` of `Real.lean` is channel `c` of the lifted field of the
words' exact values, and `forcing` the forcing `sin 2πx + cos(4πx)/2`.

`ForcingJetSpec` relates the jet of the forcing on a cell to `forcing` and its derivatives,
`LiftJetSpec` the four jets of the lifted field to `field p c`, and `LiftCoeffsSpec` the result of
the coefficients to the Fourier coefficients `coeffC 1 (field p c) k` of each channel `c < 4` and
mode `-16 ≤ k ≤ 16`, entry `33 c + (k + 16)`.  Each specification states the meaning of every
status: 3 exactly for invalid input, 0 or 1 otherwise, and empty arrays unless 0.
The master theorems take these relations, which name no definition of the program.  The call
theorems state the exact results of the Lean functions with the relations `ForcingJetCall`,
`LiftJetCall`, and `LiftCoeffsCall`, which add the equations of the calculation: status 1 exactly for
a failed step (`LiftJetFails`, `LiftFails`), and for status 0 the steps' results, among them, for
the coefficients, the composition with the bridge on the program's own inputs (`ChannelFrom`): at
each node `j/N` the sample is the lower end of the value interval of `liftJet` on the node's cell and
`η` is the largest upper bound of those intervals' widths, `M₂` is at least `m2Bound p c`, and each
channel's 33 entries are those of the result of status 0 of `fftCoeffs` on these inputs, which meets
`BridgeSpec`.
-/

namespace Library.Numerics.Fourier.Lift

open CodeLib.IEEE64 (value Finite)
open Library.Numerics.Interval (Contains Encloses)
open Library.Numerics.Interval.Jets
open Library.Numerics.Integration.Fourier (Coefficients)
open Library.Numerics.Fourier.Bridge

/-- At least 52 words, the first 52 finite. -/
def ValidParams (p : Array Float) : Prop := 52 ≤ p.size ∧ ∀ i < 52, Finite p[i]!.toBits

/-- A cell of finite ends in order. -/
def ValidCell (a b : Float) : Prop :=
  Finite a.toBits ∧ Finite b.toBits ∧ value a.toBits ≤ value b.toBits

/-- A power of two from 32 to 65,536. -/
def ValidN (N : UInt64) : Prop := ∃ m : ℕ, 5 ≤ m ∧ m ≤ 16 ∧ N.toNat = 2 ^ m

/-- Valid input of the coefficients. -/
def ValidLift (p : Array Float) (N : UInt64) : Prop := ValidParams p ∧ ValidN N

/-- The relation of `forcingJet`: status 3 in every interval exactly for an invalid cell, 0 or 1
otherwise, and a valid cell for every accepted interval; at every point `x` of the cell, the
intervals `val`, `d1`, and `d2`, when accepted, contain `a(x)`, `a'(x)`, and `a''(x)`; and the jet,
when accepted, encloses the forcing on the cell (`JetOn`). -/
def ForcingJetSpec (a b : Float) (J : Jet2) : Prop :=
  (Invalid J ↔ ¬ValidCell a b) ∧
  (ValidCell a b → ∀ I ∈ [J.val, J.d1, J.d2], I.status = 0 ∨ I.status = 1) ∧
  (∀ I ∈ [J.val, J.d1, J.d2], I.status = 0 → ValidCell a b) ∧
  (∀ x ∈ Set.Icc (value a.toBits) (value b.toBits),
    Encloses J.val (forcing x) ∧ Encloses J.d1 (a1 x) ∧ Encloses J.d2 (a2 x)) ∧
  (Accepted J → JetOn J (value a.toBits) (value b.toBits) forcing)

/-! ### The forcing's arrays -/

/-- The multipliers' real parts of the forcing's spectral sum. -/
def onesF : Array Float := #[1.0, 1.0, 1.0, 1.0, 1.0]

/-- The multipliers' imaginary parts. -/
def zerosF : Array Float := #[0.0, 0.0, 0.0, 0.0, 0.0]

/-- The coefficients' real parts, as both ends of their intervals. -/
def reF : Array Float := #[0.25, 0.0, 0.0, 0.0, 0.25]

/-- The coefficients' imaginary parts, as both ends of their intervals. -/
def imF : Array Float := #[0.0, 0.5, 0.0, -0.5, 0.0]

/-- The relation of the exact result of `forcingJet`, which the call theorem states: `ForcingJetSpec`,
and the jet is the real part of the spectral sum's jet with period 1 and the forcing's arrays. -/
def ForcingJetCall (a b : Float) (J : Jet2) : Prop :=
  ForcingJetSpec a b J ∧
    J = (Library.Numerics.Fourier.Spectral.spectralJet 1.0 a b onesF zerosF reF reF imF imF).re

/-- The relation of `liftJet`: the status is 0, 1, or 3, and 3 exactly for invalid parameters or
cell; the arrays are empty unless the status is 0; with status 0 the six arrays hold 4 finite ends,
the ends of each interval in order, and the boxes enclose the 4 channels of the lifted field with
their first and second derivatives on the cell (`JetBox`). -/
def LiftJetSpec (p : Array Float) (a b : Float) (r : JetVec) : Prop :=
  (r.status = 0 ∨ r.status = 1 ∨ r.status = 3) ∧
  (r.status = 3 ↔ ¬(ValidParams p ∧ ValidCell a b)) ∧
  (r.status ≠ 0 → r.vlo = #[] ∧ r.vhi = #[] ∧ r.d1lo = #[] ∧ r.d1hi = #[] ∧ r.d2lo = #[] ∧
    r.d2hi = #[]) ∧
  (r.status = 0 →
    (∀ xs ∈ [r.vlo, r.vhi, r.d1lo, r.d1hi, r.d2lo, r.d2hi],
      xs.size = 4 ∧ ∀ i < 4, Finite xs[i]!.toBits) ∧
    (∀ i < 4, value r.vlo[i]!.toBits ≤ value r.vhi[i]!.toBits ∧
      value r.d1lo[i]!.toBits ≤ value r.d1hi[i]!.toBits ∧
      value r.d2lo[i]!.toBits ≤ value r.d2hi[i]!.toBits) ∧
    JetBox 4 r.vlo r.vhi r.d1lo r.d1hi r.d2lo r.d2hi (value a.toBits) (value b.toBits)
      fun x c => field p c x)

/-! ### The steps of the lifted jets -/

/-- The layer `tanh(w a + d)` of the words `p[0..16)` on the forcing's jet, the first step of
`liftJet`. -/
def liftLayer (p : Array Float) (a b : Float) : JetVec :=
  jetLayer (LeanExe.build 8 fun i => p[i.toNat]!) (LeanExe.build 8 fun i => p[(i + 8).toNat]!)
    #[(forcingJet a b).val.lo] #[(forcingJet a b).val.hi] #[(forcingJet a b).d1.lo]
    #[(forcingJet a b).d1.hi] #[(forcingJet a b).d2.lo] #[(forcingJet a b).d2.hi] 8 1

/-- The affine map of the words `p[16..52)` on the layer's jets, the second step of `liftJet`. -/
def liftAffine (p : Array Float) (a b : Float) : JetVec :=
  jetAffine (LeanExe.build 32 fun i => p[(i + 16).toNat]!)
    (LeanExe.build 4 fun i => p[(i + 48).toNat]!) (liftLayer p a b).vlo (liftLayer p a b).vhi
    (liftLayer p a b).d1lo (liftLayer p a b).d1hi (liftLayer p a b).d2lo (liftLayer p a b).d2hi 4 8

/-- A step of the lifted jets is not accepted: the forcing's jet, the layer, or the affine map. -/
def LiftJetFails (p : Array Float) (a b : Float) : Prop :=
  ¬Accepted (forcingJet a b) ∨ (liftLayer p a b).status ≠ 0 ∨ (liftAffine p a b).status ≠ 0

/-- The relation of the exact result of `liftJet`, which the call theorem states: `LiftJetSpec`;
status 1 exactly for valid input with a failed step (`LiftJetFails`); and with status 0 the result
of the affine map. -/
def LiftJetCall (p : Array Float) (a b : Float) (r : JetVec) : Prop :=
  LiftJetSpec p a b r ∧ (r.status = 1 ↔ (ValidParams p ∧ ValidCell a b) ∧ LiftJetFails p a b) ∧
    (r.status = 0 → r = liftAffine p a b)

/-- The relation of a result of `liftCoeffs` with the coefficients: the status is 0, 1, or 3, and 3
exactly for invalid input; the arrays are empty unless the status is 0; with status 0 the four
arrays hold 132 floats, and entry `33 c + i` holds intervals with finite ends in order that contain
the real and imaginary parts of the coefficient `ẑ_(i-16)` of channel `c`,
`(1/1) ∫₀¹ field p c s e^(-2πi(i-16)s) ds`, for every `c < 4` and `i < 33`. -/
def LiftCoeffsSound (p : Array Float) (N : UInt64) (r : Coefficients) : Prop :=
  (r.status = 0 ∨ r.status = 1 ∨ r.status = 3) ∧
  (r.status = 3 ↔ ¬ValidLift p N) ∧
  (r.status ≠ 0 → r.relo = #[] ∧ r.rehi = #[] ∧ r.imlo = #[] ∧ r.imhi = #[]) ∧
  (r.status = 0 →
    r.relo.size = 132 ∧ r.rehi.size = 132 ∧ r.imlo.size = 132 ∧ r.imhi.size = 132 ∧
    ∀ c < 4, ∀ i < 33,
      Contains ⟨0, r.relo[33 * c + i]!, r.rehi[33 * c + i]!⟩
        (coeffC 1 (fun x => (field p c x : ℂ)) ((i : ℤ) - 16)).re ∧
      Contains ⟨0, r.imlo[33 * c + i]!, r.imhi[33 * c + i]!⟩
        (coeffC 1 (fun x => (field p c x : ℂ)) ((i : ℤ) - 16)).im)

/-! ### The steps of the calculation -/

/-- The node values of `liftCoeffs`, with the library's tables. -/
def nodes (p : Array Float) (N : UInt64) : Array NodeVal :=
  LeanExe.build N fun j =>
    nodeVal Library.Numerics.Float64.Trig.invPi Library.Numerics.Float64.Trig.halfPi p N j

/-- Channel `c`'s result of the bridge in `liftCoeffs`, with the library's tables. -/
def channelResult (p : Array Float) (N c : UInt64) : Coefficients :=
  channelCoeffs Library.Numerics.Float64.Trig.invPi Library.Numerics.Float64.Trig.halfPi p
    (nodes p N) N c

/-- A step of the calculation is not accepted: the cell, the lifted jets, or a width bound of some
node, or the estimate `M₂` or the bridge's result of some channel. -/
def LiftFails (p : Array Float) (N : UInt64) : Prop :=
  (∃ j < N.toNat, (nodes p N)[j]!.status ≠ 0) ∨ ∃ c < 4, (channelResult p N (UInt64.ofNat c)).status ≠ 0

/-- The jets of `liftJet` on the cell of node `j`, the interval of `j/N`. -/
def nodeJet (p : Array Float) (N : UInt64) (j : ℕ) : JetVec :=
  liftJet p (nodeCell N (UInt64.ofNat j)).lo (nodeCell N (UInt64.ofNat j)).hi

/-- Channel `c`'s `2N` samples that `liftCoeffs` passes to the bridge. -/
def channelSamples (p : Array Float) (N : UInt64) (c : ℕ) : Array Float :=
  samplesOf (nodes p N) N (UInt64.ofNat c)

/-- Channel `c`'s `η` that `liftCoeffs` passes to the bridge. -/
def channelEta (p : Array Float) (N : UInt64) (c : ℕ) : Float :=
  etaOf (nodes p N) N (UInt64.ofNat c)

/-- Channel `c`'s `M₂` that `liftCoeffs` passes to the bridge: the upper end of `m2I`. -/
def channelM2 (p : Array Float) (c : ℕ) : Float := (m2I p (UInt64.ofNat c)).hi

/-- Channel `c` of a result of status 0 comes from the bridge on the program's own inputs.  At every
node `j < N` the cell of `j/N` and the jets of `liftJet` on it are accepted, the sample at `2j` is
the lower end of channel `c`'s value interval of those jets and the sample at `2j + 1` is 0, and
`widthI` of that interval is accepted with an upper end at most `η`, which equals it at some
node.  `M₂` is at
least the lifting estimate, the samples lie within `η` of the channel at the nodes, and the
channel's 33 entries are those of the result of status 0 of `fftCoeffs` on these samples with
`L = 1`, `K = 16`, `M₂`, and `η`, which meets `BridgeSpec`. -/
def ChannelFrom (p : Array Float) (N : UInt64) (r : Coefficients) (c : ℕ) : Prop :=
  (∀ j < N.toNat, (nodeCell N (UInt64.ofNat j)).status = 0 ∧ (nodeJet p N j).status = 0 ∧
    (channelSamples p N c)[2 * j]! = (nodeJet p N j).vlo[c]! ∧
    (channelSamples p N c)[2 * j + 1]! = 0.0 ∧
    (widthI (nodeJet p N j).vlo[c]! (nodeJet p N j).vhi[c]!).status = 0 ∧
    value (widthI (nodeJet p N j).vlo[c]! (nodeJet p N j).vhi[c]!).hi.toBits ≤
      value (channelEta p N c).toBits) ∧
  (∃ j < N.toNat, value (channelEta p N c).toBits =
    value (widthI (nodeJet p N j).vlo[c]! (nodeJet p N j).vhi[c]!).hi.toBits) ∧
  (channelSamples p N c).size = 2 * N.toNat ∧ m2Bound p c ≤ value (channelM2 p c).toBits ∧
  SamplesNear (channelSamples p N c) 1.0 (channelEta p N c) (fun x => (field p c x : ℂ)) ∧
  channelResult p N (UInt64.ofNat c) =
    fftCoeffs (channelSamples p N c) 1.0 16 (channelM2 p c) (channelEta p N c) ∧
  BridgeSpec (channelSamples p N c) 1.0 16 (channelM2 p c) (channelEta p N c)
    (channelResult p N (UInt64.ofNat c)) ∧
  (channelResult p N (UInt64.ofNat c)).status = 0 ∧
  ∀ i < 33, r.relo[33 * c + i]! = (channelResult p N (UInt64.ofNat c)).relo[i]! ∧
    r.rehi[33 * c + i]! = (channelResult p N (UInt64.ofNat c)).rehi[i]! ∧
    r.imlo[33 * c + i]! = (channelResult p N (UInt64.ofNat c)).imlo[i]! ∧
    r.imhi[33 * c + i]! = (channelResult p N (UInt64.ofNat c)).imhi[i]!

/-- The relation of the exact result of `liftCoeffs`, which the call theorem states:
`LiftCoeffsSound`; status 1 exactly for valid input whose calculation fails (`LiftFails`); and with
status 0 each channel from the bridge on the program's own samples, `M₂`, and `η` (`ChannelFrom`). -/
def LiftCoeffsCall (p : Array Float) (N : UInt64) (r : Coefficients) : Prop :=
  LiftCoeffsSound p N r ∧ (r.status = 1 ↔ ValidLift p N ∧ LiftFails p N) ∧
    (r.status = 0 → ∀ c < 4, ChannelFrom p N r c)

/-- Channel `c` of a result of status 0 comes from the bridge, stated without the program: there
are `2N` samples with imaginary parts 0 that lie within `η` of the channel at the nodes `j/N`, an
estimate `M₂` at least the lifting estimate, and a result `s` of status 0 that meets `BridgeSpec` for
them, whose 33 entries are the channel's. -/
def ChannelBridge (p : Array Float) (N : UInt64) (r : Coefficients) (c : ℕ) : Prop :=
  ∃ (xs : Array Float) (M2 eta : Float) (s : Coefficients),
    xs.size = 2 * N.toNat ∧ (∀ j < N.toNat, xs[2 * j + 1]! = 0.0) ∧
    m2Bound p c ≤ value M2.toBits ∧
    SamplesNear xs 1.0 eta (fun x => (field p c x : ℂ)) ∧
    BridgeSpec xs 1.0 16 M2 eta s ∧ s.status = 0 ∧
    ∀ i < 33, r.relo[33 * c + i]! = s.relo[i]! ∧ r.rehi[33 * c + i]! = s.rehi[i]! ∧
      r.imlo[33 * c + i]! = s.imlo[i]! ∧ r.imhi[33 * c + i]! = s.imhi[i]!

/-- The relation of the master theorem of `liftCoeffs`, stated without the program:
`LiftCoeffsSound`, and with status 0 each channel from the bridge (`ChannelBridge`). -/
def LiftCoeffsSpec (p : Array Float) (N : UInt64) (r : Coefficients) : Prop :=
  LiftCoeffsSound p N r ∧ (r.status = 0 → ∀ c < 4, ChannelBridge p N r c)

end Library.Numerics.Fourier.Lift
