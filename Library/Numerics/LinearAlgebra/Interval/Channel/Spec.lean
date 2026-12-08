module

public import Library.Numerics.LinearAlgebra.Interval.Affine.Spec

@[expose] public section

/-!
The real specification of the channel contractions.  An array of `s n` words holds `s` boxes of
`n` elements with the channel first, the layout of a contiguous tensor of shape `(n, ...)` whose
trailing axes have `s` elements: element `j` of box `k` is at `j s + k`, and `col s k n xs` is
box `k`'s vector of values.  The outputs use the same layout with `m` channels.  The certified
quantity for box `k` is `mat m n W *ᵥ z + vec m b` for every `z` with
`col s k n lo ≤ z ≤ col s k n hi`, whose exact coordinate ranges are `affLower` and `affUpper` of
the interval affine maps on that box.  Valid input of the map without bias is `ValidChannel`;
with a bias of `m` finite elements it is the interval affine maps' `ValidBatch`, whose conditions
on `lo` and `hi` do not depend on the order of their elements.
-/

namespace Library.Numerics.LinearAlgebra.Interval.Channel

open CodeLib.IEEE64 (value Finite)

/-- The values of box `k` of `s` boxes of `n` elements stored with the channel first: element `j`
at `j s + k`. -/
noncomputable def col (s k n : ℕ) (xs : Array Float) : Fin n → ℝ :=
  fun j => value xs[j.val * s + k]!.toBits

/-- Valid input of the channel contraction without bias: `m`, `n`, and the number `s` of boxes
below `2^32`, `W` of `m n` finite elements, and `lo` and `hi` of `s n` finite elements with the
value of `lo[e]` at most that of `hi[e]`. -/
def ValidChannel (W lo hi : Array Float) (m n s : ℕ) : Prop :=
  m < 2 ^ 32 ∧ n < 2 ^ 32 ∧ s < 2 ^ 32 ∧ W.size = m * n ∧ lo.size = s * n ∧ hi.size = s * n ∧
    (∀ k < m * n, Finite W[k]!.toBits) ∧
    ∀ e < s * n, Finite lo[e]!.toBits ∧ Finite hi[e]!.toBits ∧ value lo[e]!.toBits ≤ value hi[e]!.toBits

end Library.Numerics.LinearAlgebra.Interval.Channel
