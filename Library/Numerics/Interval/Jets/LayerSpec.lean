module

public import Library.Numerics.Interval.Jets.Layer
public import Library.Numerics.Interval.Jets.Spec

@[expose] public section

/-!
The specification of the tanh of a vector of jets and of a jet layer.  A vector of `n` jets is valid
when its three boxes hold `n` finite intervals in order (`ValidJetVec`).  `JetTanhVecSpec` relates
the result of `jetTanhVec` to `t ↦ tanh (z t)` through `JetBox`, coordinate by coordinate, and
`JetLayerSpec` relates the result of `jetLayer` to `t ↦ tanh (W z(t) + b)`, the interval affine
map followed by tanh, the pointwise layer with its first and second derivatives (Hsiang, George,
and Anandkumar, arXiv:2611.09038v1, Section 2.5 and Appendices C.2 and C.3).
-/

namespace Library.Numerics.Interval.Jets

open CodeLib.IEEE64 (value Finite)
open Library.Numerics.Interval Library.Numerics.LinearAlgebra.Interval
open Library.Numerics.LinearAlgebra.Interval.Affine
open scoped Matrix

/-- `lo` and `hi` hold `n` finite intervals with `lo[k] ≤ hi[k]`. -/
def BoxOk (lo hi : Array Float) (n : ℕ) : Prop :=
  lo.size = n ∧ hi.size = n ∧
    ∀ k < n, Finite lo[k]!.toBits ∧ Finite hi[k]!.toBits ∧ value lo[k]!.toBits ≤ value hi[k]!.toBits

/-- Valid input of `jetTanhVec`: the boxes of the values and of the two derivatives hold `n`
finite intervals in order. -/
def ValidJetVec (vlo vhi d1lo d1hi d2lo d2hi : Array Float) (n : ℕ) : Prop :=
  BoxOk vlo vhi n ∧ BoxOk d1lo d1hi n ∧ BoxOk d2lo d2hi n

/-- The first `n` elements of the six arrays are at most `B` in magnitude. -/
def SmallVec (vlo vhi d1lo d1hi d2lo d2hi : Array Float) (n : ℕ) (B : ℝ) : Prop :=
  ∀ xs ∈ [vlo, vhi, d1lo, d1hi, d2lo, d2hi], ∀ k < n, |value xs[k]!.toBits| ≤ B

/-- The six arrays of `r` hold `n` finite ends, and the ends of the values lie in `[-1, 1]`. -/
def TanhOut (r : JetVec) (n : ℕ) : Prop :=
  (∀ xs ∈ [r.vlo, r.vhi, r.d1lo, r.d1hi, r.d2lo, r.d2hi], xs.size = n ∧
    ∀ k < n, Finite xs[k]!.toBits) ∧
  ∀ k < n, -1 ≤ value r.vlo[k]!.toBits ∧ value r.vhi[k]!.toBits ≤ 1

/-- The relation of `jetTanhVec`: the status is 0, 1, or 3, and 3 exactly for invalid input; an
accepted result comes from valid input, holds `n` finite ends in each array with values in
`[-1, 1]`, and encloses `t ↦ tanh (z t)` coordinate by coordinate on every cell on which the input
encloses `z`; valid input whose ends are at most `2^200` in magnitude is accepted.  Like
`JetTanhSpec`, the relation bounds no width of the derivative intervals. -/
def JetTanhVecSpec (vlo vhi d1lo d1hi d2lo d2hi : Array Float) (n : ℕ) (r : JetVec) : Prop :=
  (r.status = 0 ∨ r.status = 1 ∨ r.status = 3) ∧
  (r.status = 3 ↔ ¬ValidJetVec vlo vhi d1lo d1hi d2lo d2hi n) ∧
  (r.status = 0 → ValidJetVec vlo vhi d1lo d1hi d2lo d2hi n ∧ TanhOut r n ∧
    ∀ a c z, JetBox n vlo vhi d1lo d1hi d2lo d2hi a c z →
      JetBox n r.vlo r.vhi r.d1lo r.d1hi r.d2lo r.d2hi a c fun t k => Real.tanh (z t k)) ∧
  (ValidJetVec vlo vhi d1lo d1hi d2lo d2hi n → SmallVec vlo vhi d1lo d1hi d2lo d2hi n (2 ^ 200) →
    r.status = 0)

/-- The relation of `jetLayer`: the status is 0, 1, or 3, and 3 exactly for input that the validity
predicates of the interval affine maps reject (`ValidJetAffine`); an accepted result comes from
valid input, holds `m` finite ends in each array with values in `[-1, 1]`, and encloses
`t ↦ tanh (W z(t) + b)` coordinate by coordinate on every cell on which the input boxes enclose `z`;
valid input whose rows have magnitudes at most `2^199` on the value box, with `|bᵢ|` added, and on
the derivative boxes is accepted.  Like `JetTanhSpec`, the relation bounds no width of the
derivative intervals. -/
def JetLayerSpec (W b vlo vhi d1lo d1hi d2lo d2hi : Array Float) (m n : ℕ) (r : JetVec) : Prop :=
  (r.status = 0 ∨ r.status = 1 ∨ r.status = 3) ∧
  (r.status = 3 ↔ ¬ValidJetAffine W b vlo vhi d1lo d1hi d2lo d2hi m n) ∧
  (r.status = 0 → ValidJetAffine W b vlo vhi d1lo d1hi d2lo d2hi m n ∧ TanhOut r m ∧
    ∀ a c z, JetBox n vlo vhi d1lo d1hi d2lo d2hi a c z →
      JetBox m r.vlo r.vhi r.d1lo r.d1hi r.d2lo r.d2hi a c
        fun t i => Real.tanh ((mat m n W *ᵥ z t + vec m b) i)) ∧
  (ValidJetAffine W b vlo vhi d1lo d1hi d2lo d2hi m n →
    (∀ i : Fin m, magnitude (mat m n W i) (vec n vlo) (vec n vhi) + |vec m b i| ≤ 2 ^ 199 ∧
      magnitude (mat m n W i) (vec n d1lo) (vec n d1hi) ≤ 2 ^ 199 ∧
      magnitude (mat m n W i) (vec n d2lo) (vec n d2hi) ≤ 2 ^ 199) →
    r.status = 0)

end Library.Numerics.Interval.Jets
