module

public import Library.Numerics.LinearAlgebra.Interval.Contraction.Program
public import TestSupport.Host

@[expose] public section

/-! The inputs of the verified compiler's cases of the certified weighted sums, and the case lines
that native Lean computes for them. -/

namespace Library.Numerics.LinearAlgebra.Interval.Contraction.Cases

open TestSupport.Host Library.Numerics.Interval

def maxF : Float := Float.ofBits 0x7FEFFFFFFFFFFFFF
def minSub : Float := Float.ofBits 1
def twoM54 : Float := Float.ofBits 0x3C90000000000000
def two53 : Float := 9007199254740992.0
def tenth : Float := Float.ofBits 0x3FB999999999999A
def tenthDown : Float := Float.ofBits 0x3FB9999999999999

/-- Point intervals of the weights `w` and values `f`. -/
def points (w f : List Float) (r : Float) :
    List Float × List Float × List Float × List Float × Float :=
  (w, w, f, f, r)

/-- `n` weight and value intervals from the arbitrary values between -10 and 10 of
`TestSupport.Host`, each of width at most 2. -/
def arbitrary (n seed : Nat) : List Float × List Float × List Float × List Float :=
  let c k := (List.range n).map fun i => small (seed + 4 * i + k)
  let r k := (List.range n).map fun i => (small (seed + 4 * i + k)).abs / 10.0
  (List.zipWith (· - ·) (c 0) (r 1), List.zipWith (· + ·) (c 0) (r 1),
    List.zipWith (· - ·) (c 2) (r 3), List.zipWith (· + ·) (c 2) (r 3))

def withR (x : List Float × List Float × List Float × List Float) (r : Float) :
    List Float × List Float × List Float × List Float × Float :=
  (x.1, x.2.1, x.2.2.1, x.2.2.2, r)

/-- The real cases: the empty input with zero and nonzero remainders, sums that binary64 rounds
inward, weights and values of both signs, the weight `1/10` between adjacent floats, negative zero,
negative, NaN, and infinite remainders, products, sums, and widenings that overflow, nonfinite
and reversed elements, arrays of different lengths, and arbitrary inputs of up to 1,000 terms. -/
def sums : List (List Float × List Float × List Float × List Float × Float) :=
  [points [] [] 0.0, points [] [] 1.0,
    points [1.0, 1.0] [1.0, twoM54] 0.0,
    points [1.0, 1.0, 1.0] [two53, 1.0, -two53] 0.0,
    ([-2.0, 0.5], [1.0, 0.5], [-1.0, -4.0], [3.0, 4.0], 0.25),
    ([tenthDown, tenthDown], [tenth, tenth], [3.0, -7.0], [3.0, -7.0], 0.0),
    points [1.0] [2.0] (-0.0), points [1.0] [2.0] (-1.0), points [1.0] [2.0] (0.0 / 0.0),
    points [1.0] [2.0] (1.0 / 0.0), points [1.0] [2.0] (-minSub),
    points [maxF] [2.0] 0.0, points [maxF, maxF] [1.0, 1.0] 0.0, points [1.0] [1.0] maxF,
    points [minSub, minSub] [0.5, -0.5] minSub,
    ([1.0], [1.0], [0.0 / 0.0], [1.0], 0.0), ([1.0 / 0.0], [1.0 / 0.0], [1.0], [1.0], 0.0),
    ([2.0], [1.0], [1.0], [1.0], 0.0), ([1.0], [1.0], [2.0], [1.0], 0.0),
    ([1.0, 2.0], [1.0], [1.0, 2.0], [1.0, 2.0], 0.0), ([1.0], [1.0], [1.0], [], 0.0),
    withR (arbitrary 3 5) 0.5, withR (arbitrary 17 13) 1e-9, withR (arbitrary 100 41) 0.0,
    withR (arbitrary 1000 7) 2.0]

/-- A complex case: the real and imaginary ends of the weights and of the values, and the two
remainders. -/
abbrev CCase := List Float × List Float × List Float × List Float × List Float × List Float ×
  List Float × List Float × Float × Float

/-- Point weights `wᵢ = aᵢ + i bᵢ` and values `fᵢ = cᵢ + i dᵢ`. -/
def cpoints (w f : List (Float × Float)) (rre rim : Float) : CCase :=
  let a := w.map (·.1)
  let b := w.map (·.2)
  let c := f.map (·.1)
  let d := f.map (·.2)
  (a, a, b, b, c, c, d, d, rre, rim)

def carbitrary (n seed : Nat) (rre rim : Float) : CCase :=
  let (a, b, c, d) := arbitrary n seed
  let (e, f, g, h) := arbitrary n (seed + 4 * n)
  (a, b, e, f, c, d, g, h, rre, rim)

/-- The complex cases: the empty input, `(1 + i) (1 - i)` and other products whose parts cancel,
cancellation across terms, interval boxes, a real part that overflows while the imaginary part is
accepted and the converse, invalid remainders of either part, nonfinite and reversed elements,
arrays of different lengths, and arbitrary inputs of up to 500 terms. -/
def complexes : List CCase :=
  [cpoints [] [] 0.0 0.0, cpoints [] [] 1.0 0.5,
    cpoints [(1.0, 1.0)] [(1.0, -1.0)] 0.0 0.0,
    cpoints [(two53, 1.0), (-two53, 1.0)] [(1.0, 1.0), (1.0, -1.0)] 0.0 0.0,
    cpoints [(1.0, twoM54), (1.0, 0.0)] [(1.0, 1.0), (-1.0, 0.0)] 0.0 0.0,
    ([-1.0, 0.5], [2.0, 0.5], [0.0, -3.0], [1.0, -2.0], [1.0, -4.0], [2.0, 4.0], [-1.0, 0.0],
      [1.0, 0.0], 0.125, 0.25),
    cpoints [(maxF, 0.0)] [(2.0, 0.0)] 0.0 0.0,
    cpoints [(0.0, maxF)] [(0.0, 2.0)] 0.0 0.0,
    cpoints [(maxF, 0.0)] [(0.0, 2.0)] 0.0 0.0,
    cpoints [(1.0, 1.0)] [(1.0, 1.0)] maxF 0.0,
    cpoints [(1.0, 1.0)] [(1.0, 1.0)] (-1.0) 0.0, cpoints [(1.0, 1.0)] [(1.0, 1.0)] 0.0 (0.0 / 0.0),
    cpoints [(1.0, 1.0)] [(1.0, 1.0)] (-0.0) (-0.0),
    cpoints [(1.0, 0.0 / 0.0)] [(1.0, 1.0)] 0.0 0.0,
    ([1.0], [1.0], [2.0], [1.0], [1.0], [1.0], [1.0], [1.0], 0.0, 0.0),
    ([1.0], [1.0], [1.0, 2.0], [1.0, 2.0], [1.0], [1.0], [1.0], [1.0], 0.0, 0.0),
    ([1.0], [1.0], [1.0], [1.0], [1.0], [1.0], [1.0], [], 0.0, 0.0),
    carbitrary 3 5 0.5 0.25, carbitrary 40 19 1e-9 0.0, carbitrary 500 29 0.0 2.0]

def ivOut (X : Interval) : String := s!"{X.status} {X.lo.toBits} {X.hi.toBits}"

/-- The case lines of the module `liblinalgcontraction`: the result, the input arrays that stay
allocated, and no allocation besides them. -/
def lines : IO Unit := do
  for (wlo, whi, flo, fhi, r) in sums do
    line "liblinalgcontraction" "weightedSum" "list:i64,f64,f64"
      [arrF wlo, arrF whi, arrF flo, arrF fhi, fl r]
      s!"{ivOut (weightedSum wlo.toArray whi.toArray flo.toArray fhi.toArray r)}|4|4"
  for (wrl, wrh, wil, wih, frl, frh, fil, fih, rre, rim) in complexes do
    let res := complexWeightedSum wrl.toArray wrh.toArray wil.toArray wih.toArray frl.toArray
      frh.toArray fil.toArray fih.toArray rre rim
    line "liblinalgcontraction" "complexWeightedSum" "list:i64,f64,f64,i64,f64,f64"
      [arrF wrl, arrF wrh, arrF wil, arrF wih, arrF frl, arrF frh, arrF fil, arrF fih, fl rre, fl rim]
      s!"{ivOut res.1} {ivOut res.2}|8|8"

end Library.Numerics.LinearAlgebra.Interval.Contraction.Cases
