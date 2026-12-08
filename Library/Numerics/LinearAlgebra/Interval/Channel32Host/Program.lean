module

public import LeanExe.Dialect.Loop
public import LeanExe.Dialect.Build

@[expose] public section

/-!
The host side of the binary32 channel contraction of
`Library.Numerics.LinearAlgebra.Interval.Channel32`: the check of a launch's shape and of the
lengths of its four tensors, and the conversion of a contiguous binary32 tensor into the kernel's
buffer.  A contiguous tensor arrives as its bytes packed eight to a word in little-endian order, as
the Wasmtime and CUDA hosts read a file, with its byte count, so word `j / 2` holds element `j` in
its low 32 bits for even `j` and in its high 32 bits for odd `j`.  The kernel's buffer of an array
of `c` elements is `c` followed by one word per element, its bits in the low half, which is the
layout of an `Array Float32` in a module's memory.
-/

namespace Library.Numerics.LinearAlgebra.Interval.Channel32Host

/-- `c` contiguous binary32 values from their bytes packed eight to a word, little-endian. -/
def unpack32 (xs : Array UInt64) (c : UInt64) : Array Float32 :=
  LeanExe.build c fun j =>
    if j % 2 == 0 then Float32.ofBits xs[(j / 2).toNat]!.toUInt32
    else Float32.ofBits (xs[(j / 2).toNat]! >>> 32).toUInt32

/-- Whether the shape fits the kernel and the tensors have its lengths: `m < 2^29`, `n` and `s`
below `2^32`, the element counts `m n` and `s n` and the output count `m s` below `2^29`, the
weights `W`, the bias `b`, and the ends `lo` and `hi` of `4 m n`, `4 m`, `4 s n`, and `4 s n` bytes,
and each packed array of the words that its bytes fill. -/
def check32 (W : Array UInt64) (wBytes : UInt64) (b : Array UInt64) (bBytes : UInt64)
    (lo : Array UInt64) (loBytes : UInt64) (hi : Array UInt64) (hiBytes : UInt64)
    (m n s : UInt64) : Bool :=
  m < 536870912 && n < 4294967296 && s < 4294967296 && m * n < 536870912 &&
    s * n < 536870912 && m * s < 536870912 && wBytes == 4 * (m * n) && bBytes == 4 * m &&
    loBytes == 4 * (s * n) && hiBytes == 4 * (s * n) && W.size.toUInt64 == (wBytes + 7) / 8 &&
    b.size.toUInt64 == (bBytes + 7) / 8 && lo.size.toUInt64 == (loBytes + 7) / 8 &&
    hi.size.toUInt64 == (hiBytes + 7) / 8

end Library.Numerics.LinearAlgebra.Interval.Channel32Host
