module

public import Library.Numerics.LinearAlgebra.Interval.Affine.Program

@[expose] public section

/-!
Interval channel contractions in the channel-first layout of PyTorch's
`torch.einsum("oi,i...->o...", W, z)`.  The weight matrix `W` of `m` rows and `n` columns is
stored by rows, entry `(i, j)` at `W[i * n + j]`.  The ends `lo` and `hi` of the input hold `s`
boxes of `n` intervals with the channel first: interval `j` of box `k` at `j * s + k`, the layout
of a contiguous tensor of shape `(n, ...)` whose trailing axes have `s` elements.  Output `(i, k)`,
an interval of coordinate `i` of `W z` or `W z + b` for every `z` of box `k`, is at `i * s + k`.
The result is an `IntervalVec` of the interval affine maps: status 0 when every output is
accepted, 1 when one is rejected, and 3 for invalid input, with empty arrays for statuses 1 and 3.
-/

namespace Library.Numerics.LinearAlgebra.Interval.Channel

open Library.Numerics.Bounds Library.Numerics.Interval Library.Numerics.LinearAlgebra.Interval
open Library.Numerics.LinearAlgebra.Interval.Affine

/-- The interval of `Σⱼ W[off + j] zⱼ` for `zⱼ` in `[lo[j s + k], hi[j s + k]]` and `j < n`: the
loop of `intervalDot` on the `n` weights from `off` and the `n` intervals of column `k`. -/
def colDot (W lo hi : Array Float) (off k s n : UInt64) : Interval :=
  LeanExe.loop n (⟨0, 0.0, 0.0⟩ : Interval) fun j acc =>
    add acc (dotTerm W[(off + j).toNat]! lo[(j * s + k).toNat]! hi[(j * s + k).toNat]!)

/-- Whether `m`, `n`, and `s` are below `2^32`, `W` has `m n` finite elements, and `lo` and `hi`
have `s n` finite elements with `lo[e] ≤ hi[e]`. -/
def validChannel (W lo hi : Array Float) (m n s : UInt64) : Bool :=
  if m < 4294967296 && n < 4294967296 && s < 4294967296 && W.size.toUInt64 == m * n then
    allFinite W && validBox lo hi (s * n)
  else false

/-- Intervals of `W zₖ` for the `s` boxes `zₖ` of the channel-first input, output `(i, k)` at
`i s + k`, or status 3 for invalid input. -/
def channelMatVec (W lo hi : Array Float) (m n s : UInt64) : IntervalVec :=
  if validChannel W lo hi m n s then
    collect (LeanExe.build (m * s) fun e => colDot W lo hi (e / s * n) (e % s) s n) (m * s)
  else ⟨3, #[], #[]⟩

/-- Intervals of `W zₖ + b` for the `s` boxes `zₖ` of the channel-first input: each output of
`channelMatVec` with `b[i]` added outward, or status 3 for invalid input. -/
def channelAffine (W b lo hi : Array Float) (m n s : UInt64) : IntervalVec :=
  if validBatch W b lo hi m n s then
    collect (LeanExe.build (m * s) fun e =>
      add (colDot W lo hi (e / s * n) (e % s) s n) (point b[(e / s).toNat]!)) (m * s)
  else ⟨3, #[], #[]⟩

end Library.Numerics.LinearAlgebra.Interval.Channel
