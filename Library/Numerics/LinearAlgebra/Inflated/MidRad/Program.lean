module

public import Library.Numerics.LinearAlgebra.Inflated.MatMul.Program

@[expose] public section

/-!
The midpoint-radius product of two interval matrices.  The ends `Alo` and `Ahi` of an interval
matrix of `m` rows and `k` columns and the ends `Blo` and `Bhi` of one of `k` rows and `p` columns
are stored by rows, as for `Library.Numerics.LinearAlgebra.Float64.matMul`.  Every input interval
`[l, u]` becomes a midpoint `l/2 + u/2` rounded to nearest and a radius, the larger of the two
distances from the midpoint to the ends rounded up.  Entry `(i, j)` of the result, at index
`i p + j`, is the midpoint-radius product of row `i` and column `j`: the sum of the products of the
midpoints rounded to nearest in the order of `t` from 0, the error bound of that sum from the
error-inflated dot product's magnitude bound and `budget`, the sum of `|mA| rB + rA (|mB| + rB)`
rounded up, and the ends of the midpoint moved by the radius outward.  The result holds a status
with four arrays of `m p` words: the lower and the upper ends, the midpoints, and the radii; status
0 when every entry is accepted, 1 when an entry is rejected, and 3 for invalid input, with empty
arrays for statuses 1 and 3.
-/

namespace Library.Numerics.LinearAlgebra.Inflated.MidRad

open Library.Numerics.Bounds Library.Numerics.Interval
open Library.Numerics.LinearAlgebra.Inflated (budget magLimit)
open Library.Numerics.LinearAlgebra.Inflated.MatMul (selDotCol magBoundCol)
open Library.Numerics.LinearAlgebra.Interval.Affine (validBox)

/-- An entry of the product: its status, its two ends, its midpoint, and its radius. -/
structure MREntry where
  status : UInt64
  lo : Float
  hi : Float
  mid : Float
  rad : Float
  deriving Inhabited

/-- A matrix of intervals with the midpoints and radii of its entries: a status with four
arrays. -/
structure MRMat where
  status : UInt64
  lo : Array Float
  hi : Array Float
  mid : Array Float
  rad : Array Float
  deriving Inhabited

/-- The midpoint `l/2 + u/2` of `[l, u]`, each operation rounded to nearest. -/
def midOf (l u : Float) : Float := l * 0.5 + u * 0.5

/-- `+∞`. -/
def infWord : Float := Float.ofBits 0x7FF0000000000000

/-- A radius of `[l, u]` about `midOf l u`: the larger of `m - l` and `u - m`, each rounded up, or
`+∞` when either overflows. -/
def radOf (l u : Float) : Float :=
  let a := outSub true (midOf l u) l
  let b := outSub true u (midOf l u)
  if a.status == 0 && b.status == 0 then fmax a.value b.value else infWord

/-- The midpoints of the first `c` intervals. -/
def midArr (lo hi : Array Float) (c : UInt64) : Array Float :=
  LeanExe.build c fun e => midOf lo[e.toNat]! hi[e.toNat]!

/-- The radii of the first `c` intervals. -/
def radArr (lo hi : Array Float) (c : UInt64) : Array Float :=
  LeanExe.build c fun e => radOf lo[e.toNat]! hi[e.toNat]!

/-- `|a| rb + ra (|b| + rb)` with every operation rounded up, or status 1 when a step
overflows. -/
def radTerm (a ra b rb : Float) : Checked :=
  let x := outMul true a.abs rb
  let y := outAdd true b.abs rb
  if x.status == 0 && y.status == 0 then
    let z := outMul true ra y.value
    if z.status == 0 then outAdd true x.value z.value else rejectedChecked
  else rejectedChecked

/-- An upper bound on `Σₜ |mA[aoff + t]| rB[t p + j] + rA[aoff + t] (|mB[t p + j]| + rB[t p + j])`
for `t < k`: the terms of `radTerm` added from 0 with `outAdd` rounded up, or status 1 when a step
overflows. -/
def radCol (mA rA mB rB : Array Float) (aoff j p k : UInt64) : Checked :=
  LeanExe.loop k (⟨0, 0.0⟩ : Checked) fun t s =>
    let u := radTerm mA[(aoff + t).toNat]! rA[(aoff + t).toNat]! mB[(t * p + j).toNat]!
      rB[(t * p + j).toNat]!
    if s.status == 0 && u.status == 0 then outAdd true s.value u.value else rejectedChecked

/-- An entry of the product from the midpoints and radii of row `i` and column `j`: the midpoint
sum `c` rounded to nearest, the radius `R`, the sum of `radTerm` plus the error bound of `c`,
rounded up, and the ends `c - R` rounded down and `c + R` rounded up; zeros for `k = 0`, and
status 1 for `2^52` terms or more, a magnitude bound above `2^1021`, or an overflow. -/
def mrEntry (mA rA mB rB : Array Float) (aoff j p k : UInt64) : MREntry :=
  if k == 0 then ⟨0, 0.0, 0.0, 0.0, 0.0⟩
  else if k < 4503599627370496 then
    let s := magBoundCol mA mB mB aoff j p k
    if s.status == 0 && s.value ≤ magLimit then
      let e := budget k s.value
      let g := radCol mA rA mB rB aoff j p k
      if e.status == 0 && g.status == 0 then
        let r := outAdd true g.value e.value
        if r.status == 0 then
          let c := selDotCol false mA mB mB aoff j p k
          let x := join true (outSub false c r.value) (outAdd true c r.value)
          ⟨x.status, x.lo, x.hi, c, r.value⟩
        else ⟨1, 0.0, 0.0, 0.0, 0.0⟩
      else ⟨1, 0.0, 0.0, 0.0, 0.0⟩
    else ⟨1, 0.0, 0.0, 0.0, 0.0⟩
  else ⟨1, 0.0, 0.0, 0.0, 0.0⟩

/-- Whether `m`, `k`, and `p` are below `2^32`, `Alo` and `Ahi` have `m k` finite elements with
`Alo[e] ≤ Ahi[e]`, and `Blo` and `Bhi` have `k p` finite elements with `Blo[e] ≤ Bhi[e]`. -/
def validMR (Alo Ahi Blo Bhi : Array Float) (m k p : UInt64) : Bool :=
  if m < 4294967296 && k < 4294967296 && p < 4294967296 then
    validBox Alo Ahi (m * k) && validBox Blo Bhi (k * p)
  else false

/-- The matrix of the `c` entries `es`: status 0 with their four fields when every entry is
accepted, and status 1 with empty arrays otherwise. -/
def collectMR (es : Array MREntry) (c : UInt64) : MRMat :=
  if LeanExe.loop c true fun e ok => ok && es[e.toNat]!.status == 0 then
    ⟨0, LeanExe.build c fun e => es[e.toNat]!.lo, LeanExe.build c fun e => es[e.toNat]!.hi,
      LeanExe.build c fun e => es[e.toNat]!.mid, LeanExe.build c fun e => es[e.toNat]!.rad⟩
  else ⟨1, #[], #[], #[], #[]⟩

/-- Intervals of the entries of `X Y` for every pair of matrices `X` in `[Alo, Ahi]` and `Y` in
`[Blo, Bhi]`, with the midpoints and radii of the entries, or status 3 for invalid input. -/
def midRadMul (Alo Ahi Blo Bhi : Array Float) (m k p : UInt64) : MRMat :=
  if validMR Alo Ahi Blo Bhi m k p then
    let mA := midArr Alo Ahi (m * k)
    let rA := radArr Alo Ahi (m * k)
    let mB := midArr Blo Bhi (k * p)
    let rB := radArr Blo Bhi (k * p)
    collectMR (LeanExe.build (m * p) fun e => mrEntry mA rA mB rB (e / p * k) (e % p) p k) (m * p)
  else ⟨3, #[], #[], #[], #[]⟩

end Library.Numerics.LinearAlgebra.Inflated.MidRad
