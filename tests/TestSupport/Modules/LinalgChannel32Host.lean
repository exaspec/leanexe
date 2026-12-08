module

public import Library.Numerics.LinearAlgebra.Interval.Channel32Host.Program
public import TestSupport.Host

@[expose] public section

/-! The cases of the host functions `check32` and `unpack32` of the module `liblinalgchannel32host`,
from native Lean: tensors packed two binary32 values to a word, with odd and even counts, counts
past the packed words, NaN payloads, signed zeros, subnormals, and infinities; and shapes that fit,
byte counts that differ by one element with the same words, arrays that differ by one word, and
dimensions at and past each limit, among them products that wrap past `2^64`. -/

namespace Library.Numerics.LinearAlgebra.Interval.Channel32Host.Cases

open TestSupport.Host

/-- 32-bit patterns packed two to a word, the first in the low half; an odd count leaves the last
high half zero. -/
def pack : List UInt64 → List UInt64
  | [] => []
  | [a] => [a]
  | a :: b :: rest => (a + (b <<< 32)) :: pack rest

/-- Patterns of binary32 values: 1, -0, the smallest subnormal, the largest finite value, an
infinity, a NaN with a payload, -2.5, and values from `small`. -/
def patterns (k : Nat) : List UInt64 :=
  [0x3F800000, 0x80000000, 0x00000001, 0x7F7FFFFF, 0xFF800000, 0x7FC12345, 0xC0200000] ++
    (List.range k).map fun i => ((small i).toFloat32.toBits).toUInt64

def unpackCases : List (List UInt64 × UInt64) :=
  [([], 0), ([], 3), (pack (patterns 0), 7), (pack (patterns 0), 6), (pack (patterns 1), 8),
    (pack (patterns 10), 17), (pack (patterns 10), 20), (pack (patterns 0), 3),
    (pack ((List.range 101).map fun i => (rw i) % 4294967296), 101)]

def unpackLine (x : List UInt64 × UInt64) : IO Unit :=
  line "liblinalgchannel32host" "unpack32" "array-u64" [arrU x.1, u x.2]
    s!"{arrOut ((unpack32 x.1.toArray x.2).toList.map fun f => f.toBits.toUInt64)}|2|2"

/-- A packed tensor of `c` elements. -/
def tensor (c : Nat) : List UInt64 := List.replicate ((c + 1) / 2) 0x3F8000003F800000

/-- Its byte count. -/
def bytes (c : Nat) : UInt64 := UInt64.ofNat (4 * c)

abbrev CheckCase := List UInt64 × UInt64 × List UInt64 × UInt64 × List UInt64 × UInt64 ×
  List UInt64 × UInt64 × UInt64 × UInt64 × UInt64

/-- Tensors of the shape's counts `m n`, `m`, `s n`, `s n`. -/
def fitting (m n s : Nat) : CheckCase :=
  (tensor (m * n), bytes (m * n), tensor m, bytes m, tensor (s * n), bytes (s * n),
    tensor (s * n), bytes (s * n), UInt64.ofNat m, UInt64.ofNat n, UInt64.ofNat s)

def checkCases : List CheckCase :=
  let (W, wB, b, bB, lo, loB, hi, hiB, m, n, s) := fitting 2 3 4
  [fitting 2 3 4, fitting 1 1 1, fitting 0 0 0, fitting 0 5 1, fitting 3 5 7,
    (W, wB, b, bB, lo, bytes 11, hi, hiB, m, n, s),
    (W, wB, b, bB, lo, loB, hi, bytes 13, m, n, s),
    (W, bytes 5, b, bB, lo, loB, hi, hiB, m, n, s),
    (W, wB, b, bB, tensor 14, loB, hi, hiB, m, n, s),
    (W, wB, tensor 4, bB, lo, loB, hi, hiB, m, n, s),
    (tensor 8, wB, b, bB, lo, loB, hi, hiB, m, n, s),
    ([], 0, [], 0, [], 0, [], 0, 0, 4294967296, 0),
    ([], 0, [], 0, [], 0, [], 0, 0, 4294967295, 0),
    ([], 0, tensor 1, 4, [], 0, [], 0, 536870912, 0, 0),
    ([], 0, [], 0, [], 0, [], 0, 0, 0, 4294967296),
    ([], 0, tensor 1, 4, [], 0, [], 0, 536870911, 0, 0),
    ([], 0, tensor 1, 4, [], 0, [], 0, 536870912, 4294967296, 4294967296),
    (tensor 1, 4, [], 0, [], 0, [], 0, 0, 1, 0),
    ([], 0, tensor 1, 4, [], 0, [], 0, 1, 0, 536870912),
    ([], 0, [], 0, [], 0, [], 0, 0, 65536, 65536),
    ([], 0, [], 0, [], 0, [], 0, 0, 4294967295, 4294967295),
    ([], 18446744073709551612, [], 0, [], 0, [], 0, 0, 0, 0)]

def checkLine (x : CheckCase) : IO Unit :=
  let (W, wB, b, bB, lo, loB, hi, hiB, m, n, s) := x
  line "liblinalgchannel32host" "check32" "i64"
    [arrU W, u wB, arrU b, u bB, arrU lo, u loB, arrU hi, u hiB, u m, u n, u s]
    s!"{if check32 W.toArray wB b.toArray bB lo.toArray loB hi.toArray hiB m n s then 1 else 0}|4|4"

def lines : IO Unit := do
  for x in unpackCases do unpackLine x
  for x in checkCases do checkLine x

end Library.Numerics.LinearAlgebra.Interval.Channel32Host.Cases
