module

public import Library.Numerics.Fourier.Lift.Program
public import TestSupport.Host

@[expose] public section

/-! The inputs of the verified compiler's cases of the lifted forcing, and the case lines that
native Lean computes for them.  The parameter vectors are synthetic: dyadic weights and biases, a
vector with words after the 52nd, vectors with too few words or a nonfinite word among the first
52, weights whose estimates and sums overflow, and the zero vector. -/

namespace Library.Numerics.Fourier.Lift.Cases

open TestSupport.Host
open Library.Numerics.Interval.Jets

/-- Dyadic parameters: weights `(j + 1)/8 - 1/2`, biases `(j - 4)/16`, output weights
`((8c + j) mod 7 - 3)/8`, and output biases `c/10`. -/
def dyadic : List Float :=
  (List.range 8).map (fun j => (j.toFloat + 1.0) / 8.0 - 0.5) ++
    (List.range 8).map (fun j => (j.toFloat - 4.0) / 16.0) ++
    (List.range 32).map (fun i => ((i % 7).toFloat - 3.0) / 8.0) ++
    (List.range 4).map (fun c => c.toFloat / 10.0)

/-- The dyadic parameters followed by 8 more words, a NaN among them, which the program ignores. -/
def longer : List Float := dyadic ++ [1.0, 2.0, 3.0, nan, inf, -1.0, 0.0, 5.0]

/-- 51 words. -/
def short : List Float := dyadic.take 51

/-- A NaN among the first 52 words. -/
def withNan : List Float := dyadic.set 10 nan

/-- An infinite last bias. -/
def withInf : List Float := dyadic.set 51 inf

/-- Weights `10^300` and output weights `10^300`, whose estimate `M₂` overflows. -/
def huge : List Float :=
  (List.range 8).map (fun _ => 1e300) ++ (List.range 8).map (fun _ => 0.0) ++
    (List.range 32).map (fun _ => 1e300) ++ (List.range 4).map (fun _ => 0.0)

/-- Output weights `10^308`, whose sums in the affine map overflow. -/
def wide : List Float := dyadic.take 16 ++ (List.range 32).map (fun _ => 1e308) ++ dyadic.drop 48

/-- The zero vector, whose field is 0. -/
def zeros : List Float := (List.range 52).map fun _ => 0.0

def bitsOut (xs : Array Float) : String := arrOut (xs.toList.map Float.toBits)

def coeffsLine (r : Library.Numerics.Integration.Fourier.Coefficients) : String :=
  s!"{r.status} {bitsOut r.relo} {bitsOut r.rehi} {bitsOut r.imlo} {bitsOut r.imhi}"

def vecLine (r : JetVec) : String :=
  s!"{r.status} {bitsOut r.vlo} {bitsOut r.vhi} {bitsOut r.d1lo} {bitsOut r.d1hi} " ++
    s!"{bitsOut r.d2lo} {bitsOut r.d2hi}"

def ivOut (i : Library.Numerics.Interval.Interval) : String :=
  s!"{i.status} {i.lo.toBits} {i.hi.toBits}"

def jetOut (j : Jet2) : String := s!"{ivOut j.val} {ivOut j.d1} {ivOut j.d2}"

def jetKind : String := "list:i64,f64,f64,i64,f64,f64,i64,f64,f64"

def vecKind : String :=
  "list:i64,array-u64,array-u64,array-u64,array-u64,array-u64,array-u64"

def coeffsKind : String := "list:i64,array-u64,array-u64,array-u64,array-u64"

/-- Cells: points, nodes, a cell of `[0, 1]`, a cell across 0 and beyond `[0, 1]`, a reversed
cell, nonfinite ends, large ends, and subnormal ends. -/
def cells : List (Float × Float) :=
  [(0.0, 0.0), (0.25, 0.25), (0.3, 0.3), (0.0, 0.125), (0.0, 1.0), (-1.0, 2.0), (-3.0, -2.5),
    (0.5, 0.25), (nan, 0.0), (0.0, inf), (1e300, 1e300), (5e-324, 1e-320)]

/-- Coefficient inputs: the parameters with `N`. -/
def coeffCases : List (List Float × UInt64) :=
  [(dyadic, 32), (dyadic, 64), (dyadic, 128), (longer, 32), (zeros, 32), (dyadic, 0),
    (dyadic, 16), (dyadic, 48), (dyadic, 96), (dyadic, 131072), (dyadic, maxU), (short, 32),
    (withNan, 32), (withInf, 32), (huge, 32), (wide, 32)]

/-- The case lines of the module `fourierlift`.  `forcingJet` leaves no block allocated, `liftJet`
the host's array and the six arrays of the result, and `liftCoeffs` the host's array and the four
arrays of the result. -/
def lines : IO Unit := do
  for (a, b) in cells do
    line "fourierlift" "forcingJet" jetKind [fl a, fl b] s!"{jetOut (forcingJet a b)}|0"
  for p in [dyadic, longer, zeros, short, withNan, wide] do
    for (a, b) in cells.take 8 do
      line "fourierlift" "liftJet" vecKind [arrF p, fl a, fl b]
        s!"{vecLine (liftJet p.toArray a b)}|7"
  for (p, N) in coeffCases do
    line "fourierlift" "liftCoeffs" coeffsKind [arrF p, u N]
      s!"{coeffsLine (liftCoeffs p.toArray N)}|5"

end Library.Numerics.Fourier.Lift.Cases
