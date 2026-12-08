module

public import Library.Numerics.LinearAlgebra.Interval.Affine.Program

@[expose] public section

/-!
Affine forms in binary64.  A vector of `n` forms over `p` variables holds centers `c`, coefficients
`g`, and residual radii `r`, and a vector `h` of `p` half-widths bounds the variables: form `k`
stands for `c[k] + Σᵢ g[i n + k] tᵢ` up to a residual of magnitude at most `r[k]`, for `|tᵢ| ≤ h[i]`.
The coefficients are stored by variable, the `n` coefficients of variable `i` from `g[i n]`, so that
an affine map acts on each variable's block as on a vector.  `formAffine` computes the forms of
`W x + b` from the forms of `x`: the interval affine map encloses the exact centers and the
exact coefficients, a float in each interval becomes the new center or coefficient, and the
residual radius bounds, rounded upward with the interval matrix-vector map, the propagated residual
`Σₖ |Wⱼₖ| rₖ` plus the distance of the new center from the exact one plus each coefficient's
distance times the variable's half-width.  `formRange` encloses each form's values in an interval.
A result has status 0 when it is accepted, 1 when an interval operation is rejected, as after an
overflow, and 3 for invalid input, with empty arrays for statuses 1 and 3.
-/

namespace Library.Numerics.Interval.AffineForms

open Library.Numerics.Bounds Library.Numerics.Interval Library.Numerics.LinearAlgebra.Interval
open Library.Numerics.LinearAlgebra.Interval.Affine

/-- A vector of affine forms: a status with the centers, the coefficients, and the residual
radii. -/
structure FormVec where
  status : UInt64
  c : Array Float
  g : Array Float
  r : Array Float
  deriving Inhabited

/-- Whether every element of `xs` is finite and at least 0. -/
def allNonneg (xs : Array Float) : Bool :=
  LeanExe.loop xs.size.toUInt64 true fun i ok =>
    ok && (finite xs[i.toNat]! && 0.0 ≤ xs[i.toNat]!)

/-- Whether `c`, `g`, `r`, and `h` hold `n` forms over `p` variables with `n + p < 2^29`: finite
centers and coefficients, and finite residual radii and half-widths at least 0. -/
def validForms (c g r h : Array Float) (n p : UInt64) : Bool :=
  if n < 536870912 && p < 536870912 && n + p < 536870912 && c.size.toUInt64 == n &&
      g.size.toUInt64 == p * n && r.size.toUInt64 == n && h.size.toUInt64 == p then
    allFinite c && allFinite g && allNonneg r && allNonneg h
  else false

/-- `validForms` with `m < 2^29` and a weight matrix `W` of `m` rows and `n` columns and a bias `b`
of `m` elements, all finite. -/
def validFormAffine (W b c g r h : Array Float) (m n p : UInt64) : Bool :=
  if m < 536870912 && n < 536870912 && W.size.toUInt64 == m * n && b.size.toUInt64 == m then
    allFinite W && allFinite b && validForms c g r h n p
  else false

/-- `|x|`. -/
def absF (x : Float) : Float := if 0.0 ≤ x then x else -x

/-- A float in `[lo, hi]`: `lo/2 + hi/2` when it is finite and lies in `[lo, hi]`, and `lo`
otherwise. -/
def mid (lo hi : Float) : Float :=
  let x := 0.5 * lo + 0.5 * hi
  if finite x && lo ≤ x && x ≤ hi then x else lo

/-- The interval of `y - x` for `y` in `[lo, hi]`, rounded outward. -/
def offset (lo hi x : Float) : Interval := sub (make lo hi) (point x)

/-- The larger magnitude of the ends of `D`, a bound of `|y|` for `y` in `D`. -/
def bound (D : Interval) : Float := fmax (-D.lo) D.hi

/-- The `mid` of each of the `k` intervals of `I`. -/
def mids (I : IntervalVec) (k : UInt64) : Array Float :=
  LeanExe.build k fun e => mid I.lo[e.toNat]! I.hi[e.toNat]!

/-- The `offset` of each of the `k` intervals of `I` from the float `x[e]`. -/
def offsets (I : IntervalVec) (x : Array Float) (k : UInt64) : Array Interval :=
  LeanExe.build k fun e => offset I.lo[e.toNat]! I.hi[e.toNat]! x[e.toNat]!

/-- Whether the first `k` intervals of `D` are accepted. -/
def allAccepted (D : Array Interval) (k : UInt64) : Bool :=
  LeanExe.loop k true fun e ok => ok && D[e.toNat]!.status == 0

/-- The weights of the residual map, `m` rows of `n + 1 + p` by rows: `|Wⱼₖ|` for `k < n`, the
bound of `DC[j]` at `n`, and the bound of `DG[i m + j]` at `n + 1 + i`. -/
def resWeights (W : Array Float) (DC DG : Array Interval) (m n p : UInt64) : Array Float :=
  let N := n + 1 + p
  LeanExe.build (m * N) fun e =>
    if e % N < n then absF W[(e / N * n + e % N).toNat]!
    else if e % N == n then bound DC[(e / N).toNat]!
    else bound DG[((e % N - n - 1) * m + e / N).toNat]!

/-- The values of the residual map: `r`, then 1, then `h`. -/
def resValues (r h : Array Float) (n p : UInt64) : Array Float :=
  LeanExe.build (n + 1 + p) fun q =>
    if q < n then r[q.toNat]! else if q == n then 1.0 else h[(q - n - 1).toNat]!

/-- The forms of `W x + b` from the accepted intervals `C` of the exact centers and `G` of the exact
coefficients: the new centers and coefficients are `mid` of their intervals, `DC` and `DG` enclose
their distances from the exact values, and row `j` of the residual map sums `|Wⱼₖ| rₖ` over `k`,
the bound of `DC[j]` times 1, and the bound of `DG[i m + j]` times `h[i]` over `i`. -/
def formAffineOf (W r h : Array Float) (C G : IntervalVec) (m n p : UInt64) : FormVec :=
  let cc := mids C m
  let gc := mids G (p * m)
  let DC := offsets C cc m
  let DG := offsets G gc (p * m)
  if allAccepted DC m && allAccepted DG (p * m) then
    let v := resValues r h n p
    let R := intervalMatVec (resWeights W DC DG m n p) v v m (n + 1 + p)
    if R.status == 0 then ⟨0, cc, gc, R.hi⟩ else ⟨1, #[], #[], #[]⟩
  else ⟨1, #[], #[], #[]⟩

/-- `k` zeros. -/
def zeros (k : UInt64) : Array Float := LeanExe.build k fun _ => 0.0

/-- The forms of `W x + b` from the `n` forms of `x` over `p` variables, or status 3 for invalid
input: `intervalAffine` encloses the exact centers `W c + b`, `intervalAffineBatch` with a zero
bias the exact coefficients `W gᵢ` of each variable `i`, and `formAffineOf` makes the forms. -/
def formAffine (W b c g r h : Array Float) (m n p : UInt64) : FormVec :=
  if validFormAffine W b c g r h m n p then
    let C := intervalAffine W b c c m n
    let G := intervalAffineBatch W (zeros m) g g m n p
    if C.status == 0 && G.status == 0 then formAffineOf W r h C G m n p
    else ⟨1, #[], #[], #[]⟩
  else ⟨3, #[], #[], #[]⟩

/-- The weights of the radius map, `m` rows of `p + 1` by rows: `|g[i m + j]|` for `i < p` and
`r[j]` at `p`. -/
def rangeWeights (g r : Array Float) (m p : UInt64) : Array Float :=
  LeanExe.build (m * (p + 1)) fun e =>
    if e % (p + 1) < p then absF g[(e % (p + 1) * m + e / (p + 1)).toNat]!
    else r[(e / (p + 1)).toNat]!

/-- The values of the radius map: `h`, then 1. -/
def rangeValues (h : Array Float) (p : UInt64) : Array Float :=
  LeanExe.build (p + 1) fun q => if q < p then h[q.toNat]! else 1.0

/-- The interval of `x - R` rounded down and `x + R` rounded up. -/
def widen (x R : Float) : Interval := join true (outSub false x R) (outAdd true x R)

/-- Intervals of the values of `m` forms over `p` variables: row `j` of the radius map sums
`|g[i m + j]| h[i]` over `i` and `r[j]` times 1, rounded upward, and the interval of form `j` is
`c[j]` minus and plus that radius, rounded outward.  Status 3 for invalid input. -/
def formRange (c g r h : Array Float) (m p : UInt64) : IntervalVec :=
  if validForms c g r h m p then
    let v := rangeValues h p
    let R := intervalMatVec (rangeWeights g r m p) v v m (p + 1)
    if R.status == 0 then collect (LeanExe.build m fun j => widen c[j.toNat]! R.hi[j.toNat]!) m
    else ⟨1, #[], #[]⟩
  else ⟨3, #[], #[]⟩

end Library.Numerics.Interval.AffineForms
