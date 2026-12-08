module

public import Library.Numerics.Fourier.Spectral.Program
public import TestSupport.Host

@[expose] public section

/-! The inputs of the verified compiler's cases of the spectral sum, and the case lines that native
Lean computes for them.  A call allocates nothing, so the host's six arrays stay the only live
blocks. -/

namespace Library.Numerics.Fourier.Spectral.Cases

open TestSupport.Host Library.Numerics.Interval Library.Numerics.Interval.Jets

/-- An input: `L`, `a`, `b`, and the arrays `rre`, `rim`, `zrl`, `zrh`, `zil`, `zih`. -/
abbrev Input := Float × Float × Float × List Float × List Float × List Float × List Float ×
  List Float × List Float

/-- The inputs of the cases: `cos(2πx)` on cells of `[0, 1]` and across 0, a constant (`K = 0`),
complex multipliers and coefficient intervals of nonzero width with `K = 1, 2, 3`, a zero-width
cell, a period of `2π`, signed zeros and subnormal values, and magnitudes that overflow; and the
invalid inputs: `L` zero, negative, or NaN, a reversed or nonfinite cell, an even length, arrays of
unequal lengths, empty arrays, a NaN multiplier, an infinite end, and reversed coefficient
intervals. -/
def inputs : List Input :=
  let one := [1.0, 1.0, 1.0]
  let zero3 := [0.0, 0.0, 0.0]
  let cosC := [0.5, 0.0, 0.5]
  [(1.0, 0.0, 0.125, one, zero3, cosC, cosC, zero3, zero3),
    (1.0, 0.375, 0.5, one, zero3, cosC, cosC, zero3, zero3),
    (1.0, -0.25, 0.25, one, zero3, cosC, cosC, zero3, zero3),
    (1.0, 0.3, 0.3, one, zero3, cosC, cosC, zero3, zero3),
    (2.0, 0.0, 1.0, [2.0], [0.0], [1.5], [1.5], [0.0], [0.0]),
    (1.0, 0.0, 0.25, [1.0, 0.5, 1.0], [0.25, 0.0, -0.25], [0.25, -0.125, 0.375],
      [0.375, 0.125, 0.5], [-0.5, -0.0625, 0.25], [-0.25, 0.0625, 0.375]),
    (6.283185307179586, 1.0, 1.5, [0.5, 1.0, 2.0, 1.0, 0.5], [0.0, -1.0, 0.0, 1.0, 0.0],
      [0.1, 0.2, 0.3, 0.2, 0.1], [0.11, 0.21, 0.31, 0.21, 0.11],
      [0.0, -0.3, 0.0, 0.3, 0.0], [0.01, -0.29, 0.0, 0.31, 0.01]),
    (3.0, -1.0, 2.0, [1.0, 1.0, 1.0, 1.0, 1.0, 1.0, 1.0], [0.0, 0.0, 0.0, 0.0, 0.0, 0.0, 0.0],
      [-0.5, 0.25, -0.125, 1.0, -0.125, 0.25, -0.5], [-0.5, 0.25, -0.125, 1.0, -0.125, 0.25, -0.5],
      [0.0, 0.0, 0.0, 0.0, 0.0, 0.0, 0.0], [0.0, 0.0, 0.0, 0.0, 0.0, 0.0, 0.0]),
    (1.0, -0.0, 0.0, [-0.0, 1.0, 5e-324], [0.0, -0.0, 0.0], [5e-324, -0.0, 0.0],
      [1e-323, 0.0, 5e-324], [-0.0, 0.0, -5e-324], [0.0, 0.0, 0.0]),
    (1.0, 0.0, 1.0, one, zero3, [1e300, 0.0, 1e300], [1e300, 0.0, 1e300], zero3, zero3),
    (1e-300, 0.0, 1.0, one, zero3, cosC, cosC, zero3, zero3),
    (1.0, 0.0, 1e300, one, zero3, cosC, cosC, zero3, zero3),
    (0.0, 0.0, 0.125, one, zero3, cosC, cosC, zero3, zero3),
    (-1.0, 0.0, 0.125, one, zero3, cosC, cosC, zero3, zero3),
    (nan, 0.0, 0.125, one, zero3, cosC, cosC, zero3, zero3),
    (1.0, 0.5, 0.125, one, zero3, cosC, cosC, zero3, zero3),
    (1.0, 0.0, inf, one, zero3, cosC, cosC, zero3, zero3),
    (1.0, 0.0, 0.125, [1.0, 1.0], [0.0, 0.0], [0.5, 0.5], [0.5, 0.5], [0.0, 0.0], [0.0, 0.0]),
    (1.0, 0.0, 0.125, one, zero3, cosC, [0.5, 0.0], zero3, zero3),
    (1.0, 0.0, 0.125, [], [], [], [], [], []),
    (1.0, 0.0, 0.125, [1.0, nan, 1.0], zero3, cosC, cosC, zero3, zero3),
    (1.0, 0.0, 0.125, one, zero3, [0.5, -inf, 0.5], cosC, zero3, zero3),
    (1.0, 0.0, 0.125, one, zero3, cosC, [0.5, -1.0, 0.5], zero3, zero3)]

def ivOut (i : Interval) : String := s!"{i.status} {i.lo.toBits} {i.hi.toBits}"

def jetOut (j : Jet2) : String := s!"{ivOut j.val} {ivOut j.d1} {ivOut j.d2}"

def kind : String :=
  "list:i64,f64,f64,i64,f64,f64,i64,f64,f64,i64,f64,f64,i64,f64,f64,i64,f64,f64"

/-- The case lines of the module `spectral`. -/
def lines : IO Unit := do
  for (L, a, b, rre, rim, zrl, zrh, zil, zih) in inputs do
    let r := spectralJet L a b rre.toArray rim.toArray zrl.toArray zrh.toArray zil.toArray
      zih.toArray
    line "spectral" "spectralJet" kind
      [fl L, fl a, fl b, arrF rre, arrF rim, arrF zrl, arrF zrh, arrF zil, arrF zih]
      s!"{jetOut r.re} {jetOut r.im}|6|6"

end Library.Numerics.Fourier.Spectral.Cases
