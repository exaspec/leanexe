module

public import Library.Numerics.LinearAlgebra.Interval.Affine.Spec
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

@[expose] public section

/-!
The real specification of a network of `L` layers of width `n`.  Layer `l` has the matrix
`layerMat Ws n l` of the weights `Ws[l n n + i n + j]` and the vector `layerVec bs n l` of the bias
`bs[l n + i]`, and maps `x` to `tanh (W_l x + b_l)` coordinatewise (`layerReal`); `netReal`
composes layers `0` to `L - 1`.  The words are read as exact reals, and `ValidNet` states the input
format.
-/

namespace Library.Numerics.LinearAlgebra.TanhNet

open CodeLib.IEEE64 (value Finite)
open scoped Matrix

/-- The weight matrix of layer `l`: entry `(i, j)` is the value of `Ws[l n n + i n + j]`. -/
noncomputable def layerMat (Ws : Array Float) (n l : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  fun i j => value Ws[l * (n * n) + (i.val * n + j.val)]!.toBits

/-- The bias of layer `l`: coordinate `i` is the value of `bs[l n + i]`. -/
noncomputable def layerVec (bs : Array Float) (n l : ℕ) : Fin n → ℝ :=
  fun i => value bs[l * n + i.val]!.toBits

/-- Layer `l` on reals: `x ↦ tanh (W_l x + b_l)` coordinatewise. -/
noncomputable def layerReal (Ws bs : Array Float) (n l : ℕ) (x : Fin n → ℝ) : Fin n → ℝ :=
  fun i => Real.tanh ((layerMat Ws n l *ᵥ x + layerVec bs n l) i)

/-- The network of the first `L` layers on reals: layers `0` to `L - 1` in order. -/
noncomputable def netReal (Ws bs : Array Float) (n : ℕ) : ℕ → (Fin n → ℝ) → Fin n → ℝ
  | 0, x => x
  | L + 1, x => layerReal Ws bs n L (netReal Ws bs n L x)

/-- Valid input: `n` below `2^16`, `L` below `2^32`, `Ws` of `L n n` finite elements, `bs` of
`L n` finite elements, and `lo` and `hi` of `n` finite elements with `lo[i] ≤ hi[i]`. -/
def ValidNet (Ws bs lo hi : Array Float) (n L : ℕ) : Prop :=
  n < 2 ^ 16 ∧ L < 2 ^ 32 ∧ Ws.size = L * (n * n) ∧ bs.size = L * n ∧ lo.size = n ∧
    hi.size = n ∧ (∀ e < L * (n * n), Finite Ws[e]!.toBits) ∧ (∀ e < L * n, Finite bs[e]!.toBits) ∧
    ∀ i < n, Finite lo[i]!.toBits ∧ Finite hi[i]!.toBits ∧ value lo[i]!.toBits ≤ value hi[i]!.toBits

end Library.Numerics.LinearAlgebra.TanhNet
