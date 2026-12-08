module

public import Library.Numerics.Trajectory.Program

@[expose] public section

/-!
A positivity check for a field given on patches.  Patch `k` holds the `nx ny` coefficients
`c[k nx ny + i ny + j]` of `s^i r^j` in the local variables `s ∈ [0, hx]` and `r ∈ [0, hy]`.  The
check divides each patch into `K × K` cells, encloses the field on each cell by Horner's rule in `s`
over the intervals of the rows' polynomials in `r`, with no allocation, and certifies the cells whose lower end is
finite and at least `δ`.  When a cell fails, the field's interval at the cell's corner may lie
below `δ`, and the corner is then a witness of a violation.
-/

namespace Library.Numerics.Positivity

open Library.Numerics.Bounds Library.Numerics.Interval
open Library.Numerics.Trajectory (allFinite)

/-- Edge `e` of `K` cells of `[0, h]`: exactly 0 and `h` at the ends, and `h e / K` rounded
between. -/
def edge (h : Float) (K e : UInt64) : Float :=
  if e == 0 then 0.0 else if e == K then h else h * e.toFloat / K.toFloat

/-- Horner's rule in interval arithmetic over `R` for the `ny` coefficients
`c[base], …, c[base + ny - 1]` of `r^0, …, r^(ny-1)`, read in place: `Polynomial.hornerI` of those
coefficients without their array. -/
def rowI (c : Array Float) (base ny : UInt64) (R : Interval) : Interval :=
  if R.status == 0 then
    if ny == 0 then point 0.0
    else LeanExe.loop (ny - 1) (point c[(base + (ny - 1)).toNat]!) fun j p =>
      add (mul R p) (point c[(base + (ny - 2 - j)).toNat]!)
  else rejected

/-- The interval of patch `k` over the box `S × R`: Horner's rule in `s` whose coefficients are the
intervals of the rows' polynomials in `r`, row `i` starting at `c[k nx ny + i ny]`.  It is the
trajectory checker's `evalI` over the array of the rows' intervals, without the array. -/
def patchI (c : Array Float) (nx ny k : UInt64) (S R : Interval) : Interval :=
  if nx == 0 then point 0.0
  else LeanExe.loop (nx - 1) (rowI c (k * (nx * ny) + (nx - 1) * ny) ny R) fun i acc =>
    add (mul S acc) (rowI c (k * (nx * ny) + (nx - 2 - i) * ny) ny R)

/-- The largest finite double, the start of the least lower end. -/
def maxFloat : Float := Float.ofBits 0x7FEFFFFFFFFFFFFF

/-- One cell: cell `idx` is cell `(a, b)` of patch `k`, with `idx = k K² + a K + b`.  The state is
the status so far (0, 2 inconclusive, or 3 refuted), the least lower end of the certified cells,
and the witness `(k, s, r)` of a refutation.  A refuted state stays. -/
def cellStep (c : Array Float) (nx ny : UInt64) (hx hy : Float) (K : UInt64) (δ : Float)
    (idx : UInt64) (st : UInt64 × Float × UInt64 × Float × Float) :
    UInt64 × Float × UInt64 × Float × Float :=
  if st.1 == 3 then st
  else
    let k := idx / (K * K)
    let a := idx / K % K
    let b := idx % K
    let P := patchI c nx ny k (make (edge hx K a) (edge hx K (a + 1)))
      (make (edge hy K b) (edge hy K (b + 1)))
    if P.status == 0 && finite P.lo && δ ≤ P.lo then (st.1, fmin st.2.1 P.lo, st.2.2)
    else
      let s := edge hx K a
      let r := edge hy K b
      let Q := patchI c nx ny k (point s) (point r)
      if Q.status == 0 && Q.hi < δ && finite s && finite r && 0.0 ≤ s && s ≤ hx && 0.0 ≤ r &&
          r ≤ hy then ((3 : UInt64), st.2.1, k, s, r)
      else ((2 : UInt64), st.2.1, st.2.2)

/-- The input test: `0 < nx, ny ≤ 2^16`, a nonempty `c` whose length is a multiple of `nx ny`,
finite coefficients, finite `hx, hy > 0`, `0 < K ≤ 2^16`, and a finite `δ`. -/
def valid (c : Array Float) (nx ny : UInt64) (hx hy : Float) (K : UInt64) (δ : Float) : Bool :=
  nx != 0 && nx ≤ 65536 && ny != 0 && ny ≤ 65536 && c.size.toUInt64 != 0 &&
    c.size.toUInt64 % (nx * ny) == 0 && allFinite c && finite hx && 0.0 < hx && finite hy &&
    0.0 < hy && K != 0 && K ≤ 65536 && finite δ

/-- The positivity check: status 1 and nothing else for an input that fails `valid`; otherwise the
state after every cell of every patch, `(status, L, k, s, r)`. -/
def check (c : Array Float) (nx ny : UInt64) (hx hy : Float) (K : UInt64) (δ : Float) :
    UInt64 × Float × UInt64 × Float × Float :=
  if valid c nx ny hx hy K δ then
    LeanExe.loop (c.size.toUInt64 / (nx * ny) * (K * K))
      ((0 : UInt64), maxFloat, (0 : UInt64), 0.0, 0.0)
      fun idx st => cellStep c nx ny hx hy K δ idx st
  else ((1 : UInt64), 0.0, (0 : UInt64), 0.0, 0.0)

end Library.Numerics.Positivity
