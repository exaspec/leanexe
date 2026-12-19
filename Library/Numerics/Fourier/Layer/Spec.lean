module

public import Library.Numerics.Fourier.Layer.Program
public import Library.Numerics.Fourier.Spectral.Spec
public import Library.Numerics.Interval.Jets.LayerSpec
public import Library.Numerics.Integration.Fourier.Proof

@[expose] public section

/-!
The specification of the layer.  `layer L w b K R z x` is the exact layer
`tanh(w z(x) + b + Re S(z)(x))` with `S(z)(x) = Σ_{|k| ≤ K} R_k ẑ_k e^(2πikx/L)` and `ẑ_k` the
Fourier coefficient `coeff z L k`, `(1/L) ∫₀ᴸ z(s) e^(-2πiks/L) ds`.  For an integrable real `z` and
`R_(-k) = conj R_k` on the modes, `S(z)` is real and equals its real part (`spectralSum_real` of
`Library.Numerics.Fourier.Layer.Proof`).  The input certificate relates a real function `z` to the
input jets: on every cell of the mesh, the cell's jet encloses `z` in the sense of the jet family's
`JetOn` (`InputJets`), which implies the cell family's relation `Fits` with slope bounds over the
first-derivative intervals (`input_fits` of `Library.Numerics.Fourier.Layer.Cells`) and adds the
second derivative.  `FourierLayerSpec` relates the program's result to its input: the status is 0,
1, or 3, and 3 exactly for invalid input; the result is accepted exactly when the input is valid and
every intermediate result is accepted, the Fourier coefficients and, on every cell, the jets of the
local map, of the spectral sum, of their sum, and of tanh; an accepted result holds valid jets; and
for every `z` that meets the input certificate, each cell's output jet encloses the layer on the
cell, so that at every real point of `[0, L]` some cell's intervals contain the layer's value and
first two derivatives.
-/

namespace Library.Numerics.Fourier.Layer

open CodeLib.IEEE64 (value Finite)
open Library.Numerics.Interval Library.Numerics.Interval.Jets
open Library.Numerics.Fourier.Spectral
open Library.Numerics.Integration (node)
open Library.Numerics.Integration.Fourier (coeff ValidInput fourierCoeffs)

/-- The exact layer `y(x) = tanh(w z(x) + b + Re S(z)(x))` with
`S(z)(x) = Σ_{|k| ≤ K} R_k ẑ_k e^(2πikx/L)` and `ẑ_k = coeff z L k`. -/
noncomputable def layer (L w b : ℝ) (K : ℕ) (R : ℤ → ℂ) (z : ℝ → ℝ) (x : ℝ) : ℝ :=
  Real.tanh (w * z x + b + (spectralSum L K R (coeff z L) 0 x).re)

/-- The jet of cell `i` in six arrays of jets: the three intervals at `i`, each with status 0. -/
def cellAt (vlo vhi d1lo d1hi d2lo d2hi : Array Float) (i : ℕ) : Jet2 :=
  ⟨⟨0, vlo[i]!, vhi[i]!⟩, ⟨0, d1lo[i]!, d1hi[i]!⟩, ⟨0, d2lo[i]!, d2hi[i]!⟩⟩

/-- The input certificate: on every cell `[x_i, x_(i+1)]` of the mesh, the cell's jet encloses `z`
and its first two derivatives (the jet family's `JetOn`). -/
def InputJets (xs vlo vhi d1lo d1hi d2lo d2hi : Array Float) (z : ℝ → ℝ) : Prop :=
  ∀ i < vlo.size, JetOn (cellAt vlo vhi d1lo d1hi d2lo d2hi i) (node xs i) (node xs (i + 1)) z

/-- Valid input: the coefficient family's `ValidInput` for the mesh of `[0, L]` with the cells'
value intervals, valid input jets (the jet family's `ValidJetVec`), finite `w` and `b`, and
multipliers in two arrays of one odd length with finite parts. -/
def ValidLayer (xs vlo vhi d1lo d1hi d2lo d2hi : Array Float) (L w b : Float)
    (rre rim : Array Float) : Prop :=
  ValidInput xs vlo vhi L ∧ ValidJetVec vlo vhi d1lo d1hi d2lo d2hi vlo.size ∧ Finite w.toBits ∧
    Finite b.toBits ∧ rre.size % 2 = 1 ∧ rim.size = rre.size ∧
    ∀ j < rre.size, Finite rre[j]!.toBits ∧ Finite rim[j]!.toBits

/-- Every intermediate result of the layer is accepted: the Fourier coefficients and, on every
cell, the local jet, the real jet of the spectral sum, their sum, and its tanh. -/
def Intermediates (xs vlo vhi d1lo d1hi d2lo d2hi : Array Float) (L w b : Float)
    (rre rim : Array Float) : Prop :=
  let c := fourierCoeffs xs vlo vhi L (rre.size.toUInt64 / 2)
  c.status = 0 ∧ ∀ i < vlo.size,
    let Z := cellAt vlo vhi d1lo d1hi d2lo d2hi i
    let S := spectralJet L xs[i]! xs[i + 1]! rre rim c.relo c.rehi c.imlo c.imhi
    Accepted (localJet w b Z) ∧ Accepted S.re ∧ Accepted (jetAdd (localJet w b Z) S.re) ∧
      Accepted (jetTanh (jetAdd (localJet w b Z) S.re))

/-- The relation of `fourierLayer`.  The status is 0, 1, or 3, and 3 exactly for invalid input.
The result is accepted exactly when the input is valid and every intermediate result is accepted.
An accepted result holds one valid jet per cell, with finite ends in order and values in `[-1, 1]`,
and for every `z` that meets the input certificate: each cell's output jet encloses the layer
`y = tanh(w z + b + Re S(z))` on the cell (`JetOn`), and at every real point `x` of `[0, L]` some
cell that contains `x` has intervals that contain `y(x)`, `y'(x)`, and `y''(x)`. -/
def FourierLayerSpec (xs vlo vhi d1lo d1hi d2lo d2hi : Array Float) (L w b : Float)
    (rre rim : Array Float) (r : JetVec) : Prop :=
  (r.status = 0 ∨ r.status = 1 ∨ r.status = 3) ∧
  (r.status = 3 ↔ ¬ValidLayer xs vlo vhi d1lo d1hi d2lo d2hi L w b rre rim) ∧
  (ValidLayer xs vlo vhi d1lo d1hi d2lo d2hi L w b rre rim ∧
    Intermediates xs vlo vhi d1lo d1hi d2lo d2hi L w b rre rim → r.status = 0) ∧
  (r.status = 0 → ValidLayer xs vlo vhi d1lo d1hi d2lo d2hi L w b rre rim ∧
    Intermediates xs vlo vhi d1lo d1hi d2lo d2hi L w b rre rim ∧ TanhOut r vlo.size ∧
    (∀ i < vlo.size, JetValid (cellAt r.vlo r.vhi r.d1lo r.d1hi r.d2lo r.d2hi i)) ∧
    ∀ z, InputJets xs vlo vhi d1lo d1hi d2lo d2hi z →
      let y := layer (value L.toBits) (value w.toBits) (value b.toBits) (rre.size / 2)
        (mult rre rim (rre.size / 2)) z
      (∀ i < vlo.size, JetOn (cellAt r.vlo r.vhi r.d1lo r.d1hi r.d2lo r.d2hi i) (node xs i)
        (node xs (i + 1)) y) ∧
      ∀ x ∈ Set.Icc 0 (value L.toBits), ∃ i < vlo.size, x ∈ Set.Icc (node xs i) (node xs (i + 1)) ∧
        Contains (cellAt r.vlo r.vhi r.d1lo r.d1hi r.d2lo r.d2hi i).val (y x) ∧
        Contains (cellAt r.vlo r.vhi r.d1lo r.d1hi r.d2lo r.d2hi i).d1 (deriv y x) ∧
        Contains (cellAt r.vlo r.vhi r.d1lo r.d1hi r.d2lo r.d2hi i).d2 (deriv (deriv y) x))

end Library.Numerics.Fourier.Layer
