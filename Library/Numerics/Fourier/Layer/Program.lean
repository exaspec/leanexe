module

public import Library.Numerics.Integration.Fourier.Program
public import Library.Numerics.Fourier.Spectral.Program
public import Library.Numerics.Interval.Jets.Layer

@[expose] public section

/-!
One continuum Fourier layer with one scalar channel, `y(x) = tanh(w z(x) + b + Re S(z)(x))` with
`S(z)(x) = Σ_{|k| ≤ K} R_k ẑ_k e^(2πikx/L)`, on the cells of a mesh of `[0, L]`.  The input is a jet
of `z` on each cell, the intervals of its value and of its first two derivatives there.  The program
computes the coefficients `ẑ_k` with the coefficient family's `fourierCoeffsWith` from the cells'
value intervals, and on each cell the jet of `w z + b` with the jet family's `jetAffine`, which
applies the interval affine maps to the value and the derivatives, the jet of `Re S` with the
spectral sum's `spectralJetWith`, their sum with `jetAdd`, and `jetTanh` of the sum.  The result is
a vector of jets in the box format of the jet family, one per cell: status 0 when the coefficients
and every cell's jets are accepted, 1 when an intermediate result is rejected, as after an overflow,
and 3 for invalid input, with empty arrays unless 0.
-/

namespace Library.Numerics.Fourier.Layer

open Library.Numerics.Bounds Library.Numerics.Interval Library.Numerics.Interval.Jets
open Library.Numerics.LinearAlgebra.Interval.Affine
open Library.Numerics.Fourier.Spectral

/-- A jet whose three intervals are rejected with status 1. -/
def rejectedJet : Jet2 := ⟨⟨1, 0.0, 0.0⟩, ⟨1, 0.0, 0.0⟩, ⟨1, 0.0, 0.0⟩⟩

/-- The jet of `w z + b` on a cell from the jet `Z` of `z`: the jet family's `jetAffine` with the
matrix `[w]` and the bias `[b]`, which applies the affine family's `intervalAffine` to the value and
`intervalMatVec` to each derivative, or `rejectedJet` when it does not accept. -/
def localJet (w b : Float) (Z : Jet2) : Jet2 :=
  let A := jetAffine (LeanExe.build 1 fun _ => w) (LeanExe.build 1 fun _ => b)
    (LeanExe.build 1 fun _ => Z.val.lo) (LeanExe.build 1 fun _ => Z.val.hi)
    (LeanExe.build 1 fun _ => Z.d1.lo) (LeanExe.build 1 fun _ => Z.d1.hi)
    (LeanExe.build 1 fun _ => Z.d2.lo) (LeanExe.build 1 fun _ => Z.d2.hi) 1 1
  if A.status == 0 then jetAt A.vlo A.vhi A.d1lo A.d1hi A.d2lo A.d2hi 0 else rejectedJet

/-- The output jet on cell `i`: `jetTanh` of the sum of the local jet and the real jet of the
spectral sum on the cell `[xs[i], xs[i + 1]]` with the coefficient intervals `relo`, `rehi`,
`imlo`, and `imhi`. -/
def cellJet (inv half : Array UInt64) (xs vlo vhi d1lo d1hi d2lo d2hi : Array Float)
    (L w b : Float) (rre rim relo rehi imlo imhi : Array Float) (i : UInt64) : Jet2 :=
  let S := spectralJetWith inv half L xs[i.toNat]! xs[(i + 1).toNat]! rre rim relo rehi imlo imhi
  jetTanh (jetAdd (localJet w b (jetAt vlo vhi d1lo d1hi d2lo d2hi i)) S.re)

/-- Valid input: the coefficient family's `validInput` for the mesh `xs` of `[0, L]` with the cells'
value intervals, three boxes of one jet per cell (the jet family's `validJetVec`), finite `w` and
`b`, and multipliers in two arrays of one odd length with finite parts. -/
def validLayer (xs vlo vhi d1lo d1hi d2lo d2hi : Array Float) (L w b : Float)
    (rre rim : Array Float) : Bool :=
  Library.Numerics.Integration.Fourier.validInput xs vlo vhi L &&
    validJetVec vlo vhi d1lo d1hi d2lo d2hi vlo.size.toUInt64 && finite w && finite b &&
    rre.size.toUInt64 % 2 == 1 && rim.size.toUInt64 == rre.size.toUInt64 &&
    LeanExe.loop rre.size.toUInt64 true fun j ok =>
      ok && (finite rre[j.toNat]! && finite rim[j.toNat]!)

/-- The layer's jets on every cell, or status 1 when the coefficients or a cell's jets are not
accepted, or status 3 for invalid input. -/
def fourierLayerWith (inv half : Array UInt64) (xs vlo vhi d1lo d1hi d2lo d2hi : Array Float)
    (L w b : Float) (rre rim : Array Float) : JetVec :=
  if validLayer xs vlo vhi d1lo d1hi d2lo d2hi L w b rre rim then
    let c := Library.Numerics.Integration.Fourier.fourierCoeffsWith inv half xs vlo vhi L
      (rre.size.toUInt64 / 2)
    if c.status == 0 then
      collectJets (LeanExe.build vlo.size.toUInt64 fun i =>
        cellJet inv half xs vlo vhi d1lo d1hi d2lo d2hi L w b rre rim c.relo c.rehi c.imlo c.imhi
          i) vlo.size.toUInt64
    else ⟨1, #[], #[], #[], #[], #[], #[]⟩
  else ⟨3, #[], #[], #[], #[], #[], #[]⟩

def fourierLayer (xs vlo vhi d1lo d1hi d2lo d2hi : Array Float) (L w b : Float)
    (rre rim : Array Float) : JetVec :=
  fourierLayerWith Library.Numerics.Float64.Trig.invPi Library.Numerics.Float64.Trig.halfPi xs vlo
    vhi d1lo d1hi d2lo d2hi L w b rre rim

/-- The input check of `trigJets`: a mesh of at least two points, each of whose cells is valid input
for the spectral sum with the multipliers `one` and `zero` and the coefficient boxes.  The branch
keeps the loop's count `n - 1` from wrapping for an empty mesh, since the compiled `&&` evaluates
both operands. -/
def validTrig (xs : Array Float) (L : Float) (one zero crl crh cil cih : Array Float) : Bool :=
  if 2 ≤ xs.size.toUInt64 then
    LeanExe.loop (xs.size.toUInt64 - 1) true fun i ok =>
      ok && validSpectral L xs[i.toNat]! xs[(i + 1).toNat]! one zero crl crh cil cih
  else false

/-- The input jets of a trigonometric series `z(x) = Re Σ_{|k| ≤ K} ζ_k e^(2πikx/L)` on every cell
of the mesh `xs`, for all coefficients `ζ_k` in the boxes `[crl, crh] + i [cil, cih]`: the real jet
of the spectral sum's `spectralJetWith` with the multipliers 1 on each cell.  Status 3 for invalid
input, 0 when every cell's jet is accepted, and 1 otherwise. -/
def trigJetsWith (inv half : Array UInt64) (xs : Array Float) (L : Float)
    (crl crh cil cih : Array Float) : JetVec :=
  let one := LeanExe.build crl.size.toUInt64 fun _ => 1.0
  let zero := LeanExe.build crl.size.toUInt64 fun _ => 0.0
  if validTrig xs L one zero crl crh cil cih then
    collectJets (LeanExe.build (xs.size.toUInt64 - 1) fun i =>
      (spectralJetWith inv half L xs[i.toNat]! xs[(i + 1).toNat]! one zero crl crh cil cih).re)
      (xs.size.toUInt64 - 1)
  else ⟨3, #[], #[], #[], #[], #[], #[]⟩

def trigJets (xs : Array Float) (L : Float) (crl crh cil cih : Array Float) : JetVec :=
  trigJetsWith Library.Numerics.Float64.Trig.invPi Library.Numerics.Float64.Trig.halfPi xs L crl
    crh cil cih

end Library.Numerics.Fourier.Layer
