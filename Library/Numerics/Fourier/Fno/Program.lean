module

public import Library.Numerics.Integration.Fourier.Program
public import Library.Numerics.Fourier.Spectral.Program
public import Library.Numerics.Interval.Jets.Layer

@[expose] public section

/-!
A small continuum Fourier neural operator on the cells of a mesh of `[0, L]`, as a finite sequence
of layers of three kinds.  A field of `C` channels on the `n` cells of the mesh is a vector of jets
in the box format of the jet family, the jet of channel `c` on cell `i` at position `c n + i`.  An
affine layer (kind 0) maps `C` channels to `C'` by `y_c = Σ_c' W_cc' z_c' + b_c` at every point, the
lifting and projection maps of the paper; a tanh layer (kind 1) applies `tanh` to each channel; a
Fourier layer (kind 2) adds to the affine map the spectral term
`Σ_c' Re Σ_{|k| ≤ K} R_cc'k ẑ_c'k e^(2πikx/L)` with the Fourier coefficients `ẑ_c'k`.  A Fourier
layer with an activation is kind 2 followed by kind 1.  Any other kind is unsupported, and a network
that holds one is invalid input.

The parameters of the layers lie in one array in the order of the layers: an affine layer's `W` by
rows and then `b`; a Fourier layer's `W`, `b`, the real parts of `R` and then their imaginary parts,
`R_cc'` at position `(c C + c') m` of each part for `m = 2K + 1` multipliers, mode `k` at `k + K`.
The program computes the coefficients of every input channel once per Fourier layer, and on every
cell the jet of each output channel with the jet family's `jetAffine` on one row of `W`, the
spectral sum's `spectralJetWith` for each input channel, `jetAdd`, and `jetTanh`.  The result has
status 0 when every jet of every layer is accepted, 1 when an interval operation is rejected, as
after an overflow, and 3 for invalid input, with empty arrays unless 0.
-/

namespace Library.Numerics.Fourier.Fno

open Library.Numerics.Bounds Library.Numerics.Interval Library.Numerics.Interval.Jets
open Library.Numerics.LinearAlgebra.Interval.Affine
open Library.Numerics.Fourier.Spectral
open Library.Numerics.Integration.Fourier (Coefficients fourierCoeffWith)

/-- A jet whose three intervals are rejected with status 1. -/
def rejectedJet : Jet2 := ⟨⟨1, 0.0, 0.0⟩, ⟨1, 0.0, 0.0⟩, ⟨1, 0.0, 0.0⟩⟩

/-- The jet of the zero function: three point intervals of 0. -/
def zeroJet : Jet2 := ⟨⟨0, 0.0, 0.0⟩, ⟨0, 0.0, 0.0⟩, ⟨0, 0.0, 0.0⟩⟩

/-- The number of parameters of a layer of kind `kind` from `cin` to `cout` channels with `K`
modes. -/
def paramSize (kind cin cout K : UInt64) : UInt64 :=
  if kind == 0 then cout * cin + cout
  else if kind == 2 then cout * cin + cout + 2 * (cout * cin * (2 * K + 1))
  else 0

/-- On cell `i` of `n`, the jet of `Σ_c' W_cc' z_c' + b_c` for row `c` of the `cout × cin` matrix
`W` at `off` and the bias at `off + cout cin`: the jet family's `jetAffine` with one row, or
`rejectedJet` when it does not accept. -/
def affineCell (P : Array Float) (off cin cout : UInt64)
    (vlo vhi d1lo d1hi d2lo d2hi : Array Float) (n c i : UInt64) : Jet2 :=
  let A := jetAffine (LeanExe.build cin fun j => P[(off + c * cin + j).toNat]!)
    (LeanExe.build 1 fun _ => P[(off + cout * cin + c).toNat]!)
    (LeanExe.build cin fun j => vlo[(j * n + i).toNat]!)
    (LeanExe.build cin fun j => vhi[(j * n + i).toNat]!)
    (LeanExe.build cin fun j => d1lo[(j * n + i).toNat]!)
    (LeanExe.build cin fun j => d1hi[(j * n + i).toNat]!)
    (LeanExe.build cin fun j => d2lo[(j * n + i).toNat]!)
    (LeanExe.build cin fun j => d2hi[(j * n + i).toNat]!) 1 cin
  if A.status == 0 then jetAt A.vlo A.vhi A.d1lo A.d1hi A.d2lo A.d2hi 0 else rejectedJet

/-- The coefficients of the modes `-K, ..., K` of every channel of a field, entry `c m + j` for mode
`j - K` of channel `c`: the coefficient family's `fourierCoeffWith` on the channel's value
intervals, status 0 when every coefficient is accepted and 1 with empty arrays otherwise. -/
def coeffField (inv half : Array UInt64) (xs : Array Float) (L : Float) (vlo vhi : Array Float)
    (n cin K : UInt64) : Coefficients :=
  let m := 2 * K + 1
  let cs := LeanExe.build (cin * m) fun t =>
    fourierCoeffWith inv half xs (LeanExe.build n fun i => vlo[((t / m) * n + i).toNat]!)
      (LeanExe.build n fun i => vhi[((t / m) * n + i).toNat]!) L
      ((t % m).toInt64 - K.toInt64)
  if LeanExe.loop (cin * m) true fun t ok =>
      ok && (cs[t.toNat]!.1.status == 0 && cs[t.toNat]!.2.status == 0) then
    ⟨0, LeanExe.build (cin * m) fun t => cs[t.toNat]!.1.lo,
      LeanExe.build (cin * m) fun t => cs[t.toNat]!.1.hi,
      LeanExe.build (cin * m) fun t => cs[t.toNat]!.2.lo,
      LeanExe.build (cin * m) fun t => cs[t.toNat]!.2.hi⟩
  else ⟨1, #[], #[], #[], #[]⟩

/-- On cell `i`, the jet of `Σ_c' Re S_cc'` for output channel `c`: the sum with `jetAdd`, from the
zero jet, of the real jets of the spectral sum's `spectralJetWith` with the multipliers `R_cc'` at
`offR` (real parts) and `offR + cout cin m` (imaginary parts) and the coefficients of channel
`c'`. -/
def spectralCell (inv half : Array UInt64) (xs : Array Float) (L : Float) (P : Array Float)
    (offR cin cout K : UInt64) (relo rehi imlo imhi : Array Float) (c i : UInt64) : Jet2 :=
  let m := 2 * K + 1
  LeanExe.loop cin zeroJet fun j acc =>
    let S := spectralJetWith inv half L xs[i.toNat]! xs[(i + 1).toNat]!
      (LeanExe.build m fun k => P[(offR + (c * cin + j) * m + k).toNat]!)
      (LeanExe.build m fun k => P[(offR + cout * cin * m + (c * cin + j) * m + k).toNat]!)
      (LeanExe.build m fun k => relo[(j * m + k).toNat]!)
      (LeanExe.build m fun k => rehi[(j * m + k).toNat]!)
      (LeanExe.build m fun k => imlo[(j * m + k).toNat]!)
      (LeanExe.build m fun k => imhi[(j * m + k).toNat]!)
    jetAdd acc S.re

/-- One layer applied to a field of `cin` channels on the `n` cells of the mesh `xs`, the layer's
parameters at `off` in `P`: the vector of the `cout n` output jets, or status 1 when a jet or a
coefficient is rejected.  The kind is 0, 1, or 2 for valid input. -/
def layerJets (inv half : Array UInt64) (xs : Array Float) (L : Float) (P : Array Float)
    (kind cin cout K off : UInt64) (vlo vhi d1lo d1hi d2lo d2hi : Array Float) (n : UInt64) :
    JetVec :=
  if kind == 0 then
    collectJets (LeanExe.build (cout * n) fun k =>
      affineCell P off cin cout vlo vhi d1lo d1hi d2lo d2hi n (k / n) (k % n)) (cout * n)
  else if kind == 1 then
    collectJets (LeanExe.build (cout * n) fun k => jetTanh (jetAt vlo vhi d1lo d1hi d2lo d2hi k))
      (cout * n)
  else
    let cf := coeffField inv half xs L vlo vhi n cin K
    if cf.status == 0 then
      collectJets (LeanExe.build (cout * n) fun k =>
        jetAdd (affineCell P off cin cout vlo vhi d1lo d1hi d2lo d2hi n (k / n) (k % n))
          (spectralCell inv half xs L P (off + cout * cin + cout) cin cout K cf.relo cf.rehi
            cf.imlo cf.imhi (k / n) (k % n))) (cout * n)
    else ⟨1, #[], #[], #[], #[], #[], #[]⟩

/-- The state of the loop over the layers: the status, the position of the next layer's
parameters, and the current field. -/
structure FnoState where
  status : UInt64
  off : UInt64
  vlo : Array Float
  vhi : Array Float
  d1lo : Array Float
  d1hi : Array Float
  d2lo : Array Float
  d2hi : Array Float
  deriving Inhabited

/-- Whether layer `l` is supported and its shape is within the limits: kind 0, 1, or 2; between 1
and 256 channels on each side, equal for kind 1; and at most 1024 modes. -/
def layerOk (kinds widths modes : Array UInt64) (l : UInt64) : Bool :=
  let kind := kinds[l.toNat]!
  let cin := widths[l.toNat]!
  let cout := widths[(l + 1).toNat]!
  (kind == 0 || kind == 1 || kind == 2) && 1 ≤ cin && cin ≤ 256 && 1 ≤ cout && cout ≤ 256 &&
    (kind != 1 || cin == cout) && modes[l.toNat]! ≤ 1024

/-- The number of parameters of the first `N` layers. -/
def totalSize (kinds widths modes : Array UInt64) (N : UInt64) : UInt64 :=
  LeanExe.loop N 0 fun l acc =>
    acc + paramSize kinds[l.toNat]! widths[l.toNat]! widths[(l + 1).toNat]! modes[l.toNat]!

/-- Valid input: a mesh of `[0, L]` with `L > 0` of `n` cells, `1 ≤ n ≤ 2^20` (the panel
integrator's `validNodes`); at most 256 layers, each `layerOk`, with `widths` of one more element,
the first between 1 and 256, and `modes` of as many; finite parameters, exactly as many as the
layers take; and an input field of `widths[0] n` finite jets in order (the jet family's
`validJetVec`). -/
def validFno (xs : Array Float) (L : Float) (vlo vhi d1lo d1hi d2lo d2hi : Array Float)
    (kinds widths modes : Array UInt64) (P : Array Float) : Bool :=
  if 2 ≤ xs.size.toUInt64 && xs.size.toUInt64 ≤ 1048577 then
    let n := xs.size.toUInt64 - 1
    let N := kinds.size.toUInt64
    0.0 < L && Library.Numerics.Integration.validNodes xs 0.0 L && N ≤ 256 &&
      widths.size.toUInt64 == N + 1 && modes.size.toUInt64 == N &&
      (1 : UInt64) ≤ widths[(0 : UInt64).toNat]! && widths[(0 : UInt64).toNat]! ≤ 256 &&
      LeanExe.loop N true (fun l ok => ok && layerOk kinds widths modes l) &&
      P.size.toUInt64 == totalSize kinds widths modes N &&
      LeanExe.loop P.size.toUInt64 true (fun j ok => ok && finite P[j.toNat]!) &&
      validJetVec vlo vhi d1lo d1hi d2lo d2hi (widths[(0 : UInt64).toNat]! * n)
  else false

/-- A copy of an array, so that the loop's state owns its field and the input stays borrowed. -/
def copyArr (a : Array Float) : Array Float := LeanExe.build a.size.toUInt64 fun k => a[k.toNat]!

/-- The network applied to the input field: the loop over the layers, which keeps the first
rejection, or status 3 for invalid input. -/
def fnoWith (inv half : Array UInt64) (xs : Array Float) (L : Float)
    (vlo vhi d1lo d1hi d2lo d2hi : Array Float) (kinds widths modes : Array UInt64)
    (P : Array Float) : JetVec :=
  if validFno xs L vlo vhi d1lo d1hi d2lo d2hi kinds widths modes P then
    let n := xs.size.toUInt64 - 1
    let s := LeanExe.loop kinds.size.toUInt64
      (⟨0, 0, copyArr vlo, copyArr vhi, copyArr d1lo, copyArr d1hi, copyArr d2lo, copyArr d2hi⟩ :
        FnoState) fun l s =>
        if s.status == 0 then
          let kind := kinds[l.toNat]!
          let cin := widths[l.toNat]!
          let cout := widths[(l + 1).toNat]!
          let K := modes[l.toNat]!
          let r := layerJets inv half xs L P kind cin cout K s.off s.vlo s.vhi s.d1lo s.d1hi s.d2lo
            s.d2hi n
          ⟨r.status, s.off + paramSize kind cin cout K, r.vlo, r.vhi, r.d1lo, r.d1hi, r.d2lo,
            r.d2hi⟩
        else s
    if s.status == 0 then ⟨0, s.vlo, s.vhi, s.d1lo, s.d1hi, s.d2lo, s.d2hi⟩
    else ⟨1, #[], #[], #[], #[], #[], #[]⟩
  else ⟨3, #[], #[], #[], #[], #[], #[]⟩

def fno (xs : Array Float) (L : Float) (vlo vhi d1lo d1hi d2lo d2hi : Array Float)
    (kinds widths modes : Array UInt64) (P : Array Float) : JetVec :=
  fnoWith Library.Numerics.Float64.Trig.invPi Library.Numerics.Float64.Trig.halfPi xs L vlo vhi
    d1lo d1hi d2lo d2hi kinds widths modes P

end Library.Numerics.Fourier.Fno
