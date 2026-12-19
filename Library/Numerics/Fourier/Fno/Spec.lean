module

public import Library.Numerics.Fourier.Fno.Program
public import Library.Numerics.Fourier.Layer.Spec

@[expose] public section

/-!
The specification of the network.  A family of functions of `C` channels is `z : ℕ → ℝ → ℝ`, channel
`c` the function `z c`.  `layerMap` is the exact layer: for kind 0 the affine map
`y_c(x) = Σ_{c' < cin} W_cc' z_c'(x) + b_c`; for kind 1 `y_c(x) = tanh(z_c(x))`; for kind 2 the
affine map plus `Σ_c' Re S_cc'(x)`, where `S_cc'(x) = Σ_{|k| ≤ K} R_cc'k ẑ_c'k e^(2πikx/L)` is the
spectral sum's `spectralSum` and `ẑ_c'k` the Fourier coefficient `coeff (z c') L k`,
`(1/L) ∫₀ᴸ z_c'(s) e^(-2πiks/L) ds`.  The weights are the real values of the parameter words at the
positions that `offset` and the layer's shape give.  `netMap` composes the first `l` layers, so
`netMap … kinds.size` is the network's exact continuum model for the given parameter words.

The representation invariant common to every layer is `FieldJets`: on every cell `[x_i, x_(i+1)]` of
the mesh, the jet of channel `c` at position `c n + i` encloses `z c` with its first two derivatives
in the sense of the jet family's `JetOn`.  `FnoSound` relates the program's result to its input: the
status is 0, 1, or 3, and 3 exactly for invalid input (`ValidFno`), which includes every network
with an unsupported layer; an accepted result comes from valid input, holds valid jets of the last
layer's channels, and for every family that the input jets enclose, the output jets enclose the
network's exact model applied to it.  `FnoLimits` states input limits: bounds `B` of the parameters
and `M₀` of the input field, `2^-20 ≤ L ≤ 2^20`, and a budget, the bound of the jets that
`layerBound` composes over the layers, before every layer at most `limitOf` of its kind.  `FnoSpec`
adds to `FnoSound` that valid input within such limits is accepted.
-/

namespace Library.Numerics.Fourier.Fno

open CodeLib.IEEE64 (value Finite)
open Library.Numerics.Interval Library.Numerics.Interval.Jets
open Library.Numerics.Fourier.Spectral
open Library.Numerics.Integration (node ValidNodes)
open Library.Numerics.Integration.Fourier (coeff)
open Library.Numerics.Fourier.Layer (cellAt)

/-- The real value of the parameter at position `j`. -/
noncomputable def par (P : Array Float) (j : ℕ) : ℝ := value P[j]!.toBits

/-- The number of parameters of a layer of kind `kind` from `cin` to `cout` channels with `K`
modes. -/
def psize (kind cin cout K : ℕ) : ℕ :=
  if kind = 0 then cout * cin + cout
  else if kind = 2 then cout * cin + cout + 2 * (cout * cin * (2 * K + 1))
  else 0

/-- The position of layer `l`'s parameters: the parameters of the layers before it. -/
def offset (kinds widths modes : Array UInt64) (l : ℕ) : ℕ :=
  ∑ j ∈ Finset.range l,
    psize kinds[j]!.toNat widths[j]!.toNat widths[j + 1]!.toNat modes[j]!.toNat

/-- The affine map `y_c(x) = Σ_{j < cin} W_cj z_j(x) + b_c` with `W` by rows at `off` and `b` at
`off + cout cin`. -/
noncomputable def affineMap (P : Array Float) (off cin cout : ℕ) (z : ℕ → ℝ → ℝ) (c : ℕ)
    (x : ℝ) : ℝ :=
  (∑ j ∈ Finset.range cin, par P (off + c * cin + j) * z j x) + par P (off + cout * cin + c)

/-- The multiplier `R_k` with real part at `re + k + K` and imaginary part at `im + k + K`. -/
noncomputable def multAt (P : Array Float) (re im K : ℕ) (k : ℤ) : ℂ :=
  ⟨par P (re + (k + K).toNat), par P (im + (k + K).toNat)⟩

/-- The spectral term `Σ_{j < cin} Re S_cj(x)` with the multipliers `R_cj` at
`offR + (c cin + j) m` (real parts) and `offR + cout cin m + (c cin + j) m` (imaginary parts),
`m = 2K + 1`, and the Fourier coefficients of `z j`. -/
noncomputable def spectralMap (P : Array Float) (offR cin cout K : ℕ) (L : ℝ) (z : ℕ → ℝ → ℝ)
    (c : ℕ) (x : ℝ) : ℝ :=
  ∑ j ∈ Finset.range cin,
    (spectralSum L K (multAt P (offR + (c * cin + j) * (2 * K + 1))
      (offR + cout * cin * (2 * K + 1) + (c * cin + j) * (2 * K + 1)) K) (coeff (z j) L) 0 x).re

/-- The exact layer of kind `kind` with its parameters at `off`. -/
noncomputable def layerMap (P : Array Float) (kind cin cout K off : ℕ) (L : ℝ)
    (z : ℕ → ℝ → ℝ) : ℕ → ℝ → ℝ :=
  if kind = 0 then affineMap P off cin cout z
  else if kind = 1 then fun c x => Real.tanh (z c x)
  else fun c x =>
    affineMap P off cin cout z c x + spectralMap P (off + cout * cin + cout) cin cout K L z c x

/-- The first `l` layers of the network applied to `z`. -/
noncomputable def netMap (P : Array Float) (kinds widths modes : Array UInt64) (L : ℝ)
    (z : ℕ → ℝ → ℝ) : ℕ → ℕ → ℝ → ℝ
  | 0 => z
  | l + 1 => layerMap P kinds[l]!.toNat widths[l]!.toNat widths[l + 1]!.toNat modes[l]!.toNat
      (offset kinds widths modes l) L (netMap P kinds widths modes L z l)

/-- The representation invariant: on every cell of the mesh, the jet of channel `c` at position
`c n + i` encloses `z c` and its first two derivatives, for every channel below `C`. -/
def FieldJets (xs : Array Float) (n C : ℕ) (vlo vhi d1lo d1hi d2lo d2hi : Array Float)
    (z : ℕ → ℝ → ℝ) : Prop :=
  ∀ c < C, ∀ i < n,
    JetOn (cellAt vlo vhi d1lo d1hi d2lo d2hi (c * n + i)) (node xs i) (node xs (i + 1)) (z c)

/-- Layer `l` is supported and within the limits: kind 0, 1, or 2; between 1 and 256 channels on
each side, equal for kind 1; at most 1024 modes. -/
def LayerOk (kinds widths modes : Array UInt64) (l : ℕ) : Prop :=
  (kinds[l]!.toNat = 0 ∨ kinds[l]!.toNat = 1 ∨ kinds[l]!.toNat = 2) ∧
    1 ≤ widths[l]!.toNat ∧ widths[l]!.toNat ≤ 256 ∧ 1 ≤ widths[l + 1]!.toNat ∧
    widths[l + 1]!.toNat ≤ 256 ∧ (kinds[l]!.toNat = 1 → widths[l]!.toNat = widths[l + 1]!.toNat) ∧
    modes[l]!.toNat ≤ 1024

/-- Valid input: a mesh `xs` of `[0, L]` with `L > 0` and `n = xs.size - 1` cells,
`1 ≤ n ≤ 2^20`; at most 256 layers, each `LayerOk`, `widths` of one element more, the first
between 1 and 256, and `modes` of as many; finite parameters, exactly as many as the layers take; and an input field of
`widths[0] n` jets with finite ends in order. -/
def ValidFno (xs : Array Float) (L : Float) (vlo vhi d1lo d1hi d2lo d2hi : Array Float)
    (kinds widths modes : Array UInt64) (P : Array Float) : Prop :=
  2 ≤ xs.size ∧ xs.size ≤ 2 ^ 20 + 1 ∧ 0 < value L.toBits ∧ ValidNodes xs 0.0 L ∧
    kinds.size ≤ 256 ∧ widths.size = kinds.size + 1 ∧ modes.size = kinds.size ∧
    1 ≤ widths[0]!.toNat ∧ widths[0]!.toNat ≤ 256 ∧ (∀ l < kinds.size, LayerOk kinds widths modes l) ∧
    P.size = offset kinds widths modes kinds.size ∧ (∀ j < P.size, Finite P[j]!.toBits) ∧
    ValidJetVec vlo vhi d1lo d1hi d2lo d2hi (widths[0]!.toNat * (xs.size - 1))

/-- The soundness relation of `fno`.  The status is 0, 1, or 3, and 3 exactly for invalid input, which
includes every network with an unsupported layer.  An accepted result comes from valid input,
holds `widths[N] n` jets with finite ends in order for the `N` layers and `n` cells, and for every
family `z` whose channels the input jets enclose on every cell, the output jets enclose every
channel of the network's exact model `netMap … N z` on every cell. -/
def FnoSound (xs : Array Float) (L : Float) (vlo vhi d1lo d1hi d2lo d2hi : Array Float)
    (kinds widths modes : Array UInt64) (P : Array Float) (r : JetVec) : Prop :=
  (r.status = 0 ∨ r.status = 1 ∨ r.status = 3) ∧
  (r.status = 3 ↔ ¬ValidFno xs L vlo vhi d1lo d1hi d2lo d2hi kinds widths modes P) ∧
  (r.status = 0 → ValidFno xs L vlo vhi d1lo d1hi d2lo d2hi kinds widths modes P ∧
    ValidJetVec r.vlo r.vhi r.d1lo r.d1hi r.d2lo r.d2hi
      (widths[kinds.size]!.toNat * (xs.size - 1)) ∧
    ∀ z, FieldJets xs (xs.size - 1) widths[0]!.toNat vlo vhi d1lo d1hi d2lo d2hi z →
      FieldJets xs (xs.size - 1) widths[kinds.size]!.toNat r.vlo r.vhi r.d1lo r.d1hi r.d2lo r.d2hi
        (netMap P kinds widths modes (value L.toBits) z kinds.size))

/-! ### The stated limits of acceptance -/

/-- The bound of the intervals of `ω = 2πk/L` for `|k| ≤ K`. -/
noncomputable def omegaB (K : ℕ) (L : ℝ) : ℝ := 31 * (K + 1) / L + 1

/-- The bound of the terms that one mode adds to the real jet of the spectral sum, for `ω` at most
`Ω`, multipliers at most `B`, and coefficients at most `Z`. -/
noncomputable def specT (Ω B Z : ℝ) : ℝ := 300 * (Ω + 1) ^ 2 * (B * Z + 1)

/-- The bound of the real jet of one channel's spectral sum, `(2K + 1)(2T + 1)`, with the
coefficient bound `4M + 3`. -/
noncomputable def chanBound (K : ℕ) (L B M : ℝ) : ℝ :=
  (2 * K + 1) * (2 * specT (omegaB K L) B (2 * (2 * (M * 1) + 1) + 1) + 1)

/-- The bound of the output jets of a layer of kind `kind` from `cin` channels with `K` modes, for
input jets at most `M` and parameters at most `B`: `2 (cin B M + B) + 1` for an affine layer,
`2^8 M^2` for tanh, and for a Fourier layer the affine bound plus the spectral term's bound
`2 cin S + cin`, doubled and increased by 1 for the sum. -/
noncomputable def layerBound (kind cin K : ℕ) (L B M : ℝ) : ℝ :=
  if kind = 0 then 2 * (cin * B * M + B) + 1
  else if kind = 1 then 2 ^ 8 * M ^ 2
  else 2 * ((2 * (cin * B * M + B) + 1) + (2 * cin * chanBound K L B M + cin)) + 1

/-- The bound of the jets after the first `l` layers, from a bound `M₀` of the input jets. -/
noncomputable def budget (kinds widths modes : Array UInt64) (L B M₀ : ℝ) : ℕ → ℝ
  | 0 => M₀
  | l + 1 => layerBound kinds[l]!.toNat widths[l]!.toNat modes[l]!.toNat L B
      (budget kinds widths modes L B M₀ l)

/-- The largest budget of the input of a layer of kind `kind` within the stated limits: `2^700` for
an affine layer, `2^200` for tanh, and `2^390` for a Fourier layer. -/
noncomputable def limitOf (kind : ℕ) : ℝ :=
  if kind = 0 then 2 ^ 700 else if kind = 1 then 2 ^ 200 else 2 ^ 390

/-- The stated input limits of acceptance: `2^-20 ≤ L ≤ 2^20`; parameters at most `B` with
`1 ≤ B ≤ 2^100`; the ends of the input field at most `M₀` with `1 ≤ M₀`; and the budget before
every layer at most `limitOf` of the layer's kind. -/
def FnoLimits (xs : Array Float) (L : Float) (vlo vhi d1lo d1hi d2lo d2hi : Array Float)
    (kinds widths modes : Array UInt64) (P : Array Float) (B M₀ : ℝ) : Prop :=
  1 / 2 ^ 20 ≤ value L.toBits ∧ value L.toBits ≤ 2 ^ 20 ∧ 1 ≤ B ∧ B ≤ 2 ^ 100 ∧
    (∀ j < P.size, |value P[j]!.toBits| ≤ B) ∧ 1 ≤ M₀ ∧
    (∀ a ∈ [vlo, vhi, d1lo, d1hi, d2lo, d2hi], ∀ k < widths[0]!.toNat * (xs.size - 1),
      |value a[k]!.toBits| ≤ M₀) ∧
    ∀ l < kinds.size,
      budget kinds widths modes (value L.toBits) B M₀ l ≤ limitOf kinds[l]!.toNat

/-- The relation of `fno`: `FnoSound`, and valid input within the stated limits `FnoLimits` for
some bounds `B` and `M₀` is accepted, with output jets at most the budget after the last layer. -/
def FnoSpec (xs : Array Float) (L : Float) (vlo vhi d1lo d1hi d2lo d2hi : Array Float)
    (kinds widths modes : Array UInt64) (P : Array Float) (r : JetVec) : Prop :=
  FnoSound xs L vlo vhi d1lo d1hi d2lo d2hi kinds widths modes P r ∧
  (ValidFno xs L vlo vhi d1lo d1hi d2lo d2hi kinds widths modes P →
    ∀ B M₀ : ℝ, FnoLimits xs L vlo vhi d1lo d1hi d2lo d2hi kinds widths modes P B M₀ →
      r.status = 0 ∧ ∀ k < widths[kinds.size]!.toNat * (xs.size - 1),
        Small (cellAt r.vlo r.vhi r.d1lo r.d1hi r.d2lo r.d2hi k)
          (budget kinds widths modes (value L.toBits) B M₀ kinds.size))

end Library.Numerics.Fourier.Fno
