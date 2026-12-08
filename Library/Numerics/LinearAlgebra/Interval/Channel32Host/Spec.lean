module

public import Library.Numerics.LinearAlgebra.Interval.Channel32Host.Program
public import Mathlib.Tactic

@[expose] public section

/-!
The specification of the host functions.  A contiguous binary32 tensor arrives as its bytes packed
eight to a word in little-endian order; `packedBits xs j` is bits `32 j` to `32 j + 31` of those
bytes, the bits of element `j`.  `Unpacks xs c ys` states that `ys` holds the `c` elements of that
tensor, each the binary32 value of its bits, and that `xs` has the words of `c` elements.  Lean's
`Float32.ofBits` gives the canonical NaN `0x7FC00000` for every NaN pattern, so a NaN element keeps
its class and loses its payload.  A tensor is its packed words with its byte count, the first
bytes of the words, as `Library.Bytes.bytes msg n` reads a byte string; `ShapeFits` states the
shape's limits and the four tensors' byte counts and words.
-/

namespace Library.Numerics.LinearAlgebra.Interval.Channel32Host

/-- Bits `32 j` to `32 j + 31` of a tensor's bytes packed eight to a word, little-endian: bytes
`4 j` to `4 j + 3`, which lie in the low half of word `j / 2` for even `j` and in its high half for
odd `j`. -/
def packedBits (xs : Array UInt64) (j : ℕ) : ℕ := xs[j / 2]!.toNat / 2 ^ (32 * (j % 2)) % 2 ^ 32

/-- `ys` holds the `c` binary32 elements of the tensor whose bytes `xs` packs, element `j` the
binary32 value of `packedBits xs j`, and `xs` has at least the `(c + 1) / 2` words of `c`
elements. -/
def Unpacks (xs : Array UInt64) (c : ℕ) (ys : Array Float32) : Prop :=
  ys.size = c ∧ (c + 1) / 2 ≤ xs.size ∧
    ∀ j < c, ys[j]! = Float32.ofBits (UInt32.ofNat (packedBits xs j))

/-- The shape fits the kernel and the tensors have its lengths: `m < 2^29`, `n` and `s` below
`2^32`, the element counts `m n` and `s n` and the output count `m s` below `2^29`, the weights `W`,
the bias `b`, and the ends `lo` and `hi` of `4 m n`, `4 m`, `4 s n`, and `4 s n` bytes, and each
packed array of the `(bytes + 7) / 8` words that its bytes fill. -/
def ShapeFits (W : Array UInt64) (wBytes : ℕ) (b : Array UInt64) (bBytes : ℕ) (lo : Array UInt64)
    (loBytes : ℕ) (hi : Array UInt64) (hiBytes : ℕ) (m n s : ℕ) : Prop :=
  m < 2 ^ 29 ∧ n < 2 ^ 32 ∧ s < 2 ^ 32 ∧ m * n < 2 ^ 29 ∧ s * n < 2 ^ 29 ∧ m * s < 2 ^ 29 ∧
    wBytes = 4 * (m * n) ∧ bBytes = 4 * m ∧ loBytes = 4 * (s * n) ∧ hiBytes = 4 * (s * n) ∧
    W.size = (wBytes + 7) / 8 ∧ b.size = (bBytes + 7) / 8 ∧ lo.size = (loBytes + 7) / 8 ∧
    hi.size = (hiBytes + 7) / 8

end Library.Numerics.LinearAlgebra.Interval.Channel32Host
