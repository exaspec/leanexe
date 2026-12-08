module

public import Library.Numerics.Integration.Fourier.Program
public import TestSupport.Host

@[expose] public section

/-! The inputs of the verified compiler's cases of the Fourier coefficients, and the case lines that
native Lean computes for them. -/

namespace Library.Numerics.Integration.Fourier.Cases

open TestSupport.Host Library.Numerics.Interval

def maxF : Float := Float.ofBits 0x7FEFFFFFFFFFFFFF

/-- The uniform mesh of `n` cells of `[0, L]`, computed as `L i / n` with its last point set to
`L`. -/
def uniform (L : Float) (n : Nat) : List Float :=
  (List.range (n + 1)).map fun i => if i == n then L else L * i.toFloat / n.toFloat

/-- Intervals of `sin(2πs/L)` on the cells of a mesh: the binary64 sine at the cells' ends, the
smaller less and the larger plus the cell's width. -/
def sineCells (L : Float) (xs : List Float) : List Float × List Float :=
  let w := 6.283185307179586 / L
  let pairs := xs.zip xs.tail
  (pairs.map fun (x, y) => min (Float.sin (w * x)) (Float.sin (w * y)) - (y - x) * w,
    pairs.map fun (x, y) => max (Float.sin (w * x)) (Float.sin (w * y)) + (y - x) * w)

/-- A mesh of `[0, L]` for `L` the last of `n` sorted arbitrary values from `TestSupport.Host`
shifted to start at 0, with arbitrary intervals on the cells. -/
def arbitrary (n seed : Nat) : List Float × List Float × List Float × Float :=
  let pts := ((List.range n).map fun i => (small (seed + 3 * i)).abs + 0.25).mergeSort (· ≤ ·)
  let xs := 0.0 :: pts
  let c := (List.range n).map fun i => small (seed + 3 * i + 1)
  let r := (List.range n).map fun i => (small (seed + 3 * i + 2)).abs / 10.0
  (xs, List.zipWith (· - ·) c r, List.zipWith (· + ·) c r, xs.getLast!)

def ones (n : Nat) : List Float := (List.range n).map fun _ => 1.0

/-- The cases of `fourierCoeff`: a constant and a sinusoid at the modes 0, ±1, and 2, arbitrary
meshes and intervals, a cell of length 0, the largest modes, an integrand that overflows, a tiny
domain, and invalid domains, meshes, intervals, and modes. -/
def single : List (List Float × List Float × List Float × Float × Int64) :=
  let u4 := uniform 1.0 4
  let u16 := uniform 1.0 16
  let (s16l, s16h) := sineCells 1.0 u16
  let (a1, a2, a3, aL) := arbitrary 12 7
  let (b1, b2, b3, bL) := arbitrary 100 41
  [(u4, ones 4, ones 4, 1.0, 0), (u4, ones 4, ones 4, 1.0, 1), (u4, ones 4, ones 4, 1.0, -1),
    (u4, ones 4, ones 4, 1.0, 2),
    (u16, s16l, s16h, 1.0, 1), (u16, s16l, s16h, 1.0, -1), (u16, s16l, s16h, 1.0, 0),
    (uniform 6.0 8, ones 8, ones 8, 6.0, 3),
    (a1, a2, a3, aL, 3), (a1, a2, a3, aL, -5), (b1, b2, b3, bL, 17),
    ([0.0, 0.5, 0.5, 1.0], [1.0, -1e300, 2.0], [1.5, 1e300, 3.0], 1.0, 1),
    (u4, ones 4, ones 4, 1.0, 9007199254740992), (u4, ones 4, ones 4, 1.0, -9007199254740992),
    ([0.0, 1.0], [-maxF], [maxF], 1.0, 1),
    ([0.0, 5e-324], [1.0], [1.0], 5e-324, 1), ([0.0, 5e-324], [1.0], [1.0], 5e-324, 0),
    (u4, ones 4, ones 4, 1.0, 9007199254740993), (u4, ones 4, ones 4, 1.0, Int64.minValue),
    ([0.0], [], [], 0.0, 0), ([0.0, -1.0], [1.0], [1.0], -1.0, 0),
    ([0.0, 1.0], [1.0], [1.0], 0.0 / 0.0, 0), ([0.0, 1.0 / 0.0], [1.0], [1.0], 1.0 / 0.0, 0),
    ([0.5, 1.0], [1.0], [1.0], 1.0, 0), ([0.0, 1.0], [1.0], [1.0], 2.0, 0),
    ([0.0, 1.0], [2.0], [1.0], 1.0, 0), ([0.0, 1.0], [0.0 / 0.0], [1.0], 1.0, 0),
    ([0.0, 1.0], [1.0, 1.0], [1.0, 1.0], 1.0, 0), ([0.0, 1.0], [1.0], [], 1.0, 0)]

/-- The cases of `fourierCoeffs`: the modes `-K, ..., K` for `K` from 0 to 4 on a constant, a
sinusoid, and arbitrary input, an integrand that overflows, and invalid input and counts. -/
def multi : List (List Float × List Float × List Float × Float × UInt64) :=
  let u4 := uniform 1.0 4
  let u16 := uniform 1.0 16
  let (s16l, s16h) := sineCells 1.0 u16
  let (a1, a2, a3, aL) := arbitrary 12 7
  [(u4, ones 4, ones 4, 1.0, 0), (u4, ones 4, ones 4, 1.0, 1), (u16, s16l, s16h, 1.0, 2),
    (a1, a2, a3, aL, 4), ([0.0, 1.0], [-maxF], [maxF], 1.0, 1),
    (u4, ones 4, ones 4, 1.0, 9007199254740993), ([0.0, 1.0], [1.0], [1.0], 0.0, 1),
    ([0.0, 1.0], [2.0], [1.0], 1.0, 1)]

def ivOut (X : Interval) : String := s!"{X.status} {X.lo.toBits} {X.hi.toBits}"

def bitsOut (xs : Array Float) : String := arrOut (xs.toList.map Float.toBits)

def coeffsOut (r : Coefficients) : String :=
  s!"{r.status} {bitsOut r.relo} {bitsOut r.rehi} {bitsOut r.imlo} {bitsOut r.imhi}"

/-- The case lines of the module `libfouriercoeff`: the result; the input arrays, and for
`fourierCoeffs` the four output arrays, that stay allocated; and at most the ten arrays that each
mode builds, with the array of the modes for `fourierCoeffs`, besides them. -/
def lines : IO Unit := do
  for (xs, zlo, zhi, L, k) in single do
    let r := fourierCoeff xs.toArray zlo.toArray zhi.toArray L k
    line "libfouriercoeff" "fourierCoeff" "list:i64,f64,f64,i64,f64,f64"
      [arrF xs, arrF zlo, arrF zhi, fl L, u k.toUInt64]
      s!"{ivOut r.1} {ivOut r.2}|3|13"
  for (xs, zlo, zhi, L, K) in multi do
    let most := 3 + 4 + 1 + 10 * (2 * K.toNat + 1)
    line "libfouriercoeff" "fourierCoeffs" "list:i64,array-u64,array-u64,array-u64,array-u64"
      [arrF xs, arrF zlo, arrF zhi, fl L, u K]
      (s!"{coeffsOut (fourierCoeffs xs.toArray zlo.toArray zhi.toArray L K)}|7|" ++
        s!"{if K > 1000 then 8 else most}")

end Library.Numerics.Integration.Fourier.Cases
