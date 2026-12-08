module

public import Library.Numerics.Integration.Program
public import Library.Numerics.LinearAlgebra.Interval.Affine.Program

@[expose] public section

/-!
The two-point Gauss–Legendre rule on a mesh.  On cell `i`, `[xs[i], xs[i+1]]` with width `hᵢ` and
center `cᵢ`, the rule takes `(hᵢ/2)(f(n₁) + f(n₂))` at the nodes `n₁,₂ = cᵢ ∓ (hᵢ/2)/√3`.  The
interval `gqI` holds the two adjacent doubles around `1/√3`, and `gaussNode` encloses a node from
it and the cell's ends.  The caller gives intervals of `f` at the two nodes of each cell, at
indices `2i` and `2i + 1` of `flo` and `fhi`, and a bound `m4[i]` of `|f⁗|` on the cell.
`gaussLegendre2` averages each cell's two intervals and sums the cells' widths times these
averages with the quadrature contractions' `weightedSum`, as the panel integrator's programs do,
widened by an upper bound of the remainder `Σᵢ m4[i] hᵢ⁵ / 4320`.  `gaussNodes` returns the node
enclosures, and
`gaussPolynomial` computes the intervals of a polynomial on them with the polynomial library's
`hornerI`.  The results are intervals of the library with status 0 when accepted, 1 when an
interval or a rounded value is rejected, and 3 for invalid input.
-/

namespace Library.Numerics.Integration.Gauss

open Library.Numerics.Bounds Library.Numerics.Interval Library.Numerics.Polynomial
open Library.Numerics.LinearAlgebra.Interval.Contraction (weightedSum)
open Library.Numerics.LinearAlgebra.Interval.Affine (IntervalVec)
open Library.Numerics.Integration

/-- The doubles on each side of `1/√3`, the positive root of `P₂(t) = (3t² - 1)/2`. -/
abbrev gqI : Interval := ⟨0, Float.ofBits 0x3FE279A74590331C, Float.ofBits 0x3FE279A74590331D⟩

/-- A double at or above `1/4320`, the constant of the rule's remainder. -/
abbrev c4320 : Float := Float.ofBits 0x3F2E573AC901E574

/-- An interval of a node of the cell `[x, y]`: `c - (h/2)/√3` for `s = false` and `c + (h/2)/√3`
for `s = true`. -/
def gaussNode (x y : Float) (s : Bool) : Interval :=
  let c := mul (add ⟨0, x, x⟩ ⟨0, y, y⟩) (point 0.5)
  let e := mul (mul (sub ⟨0, y, y⟩ ⟨0, x, x⟩) (point 0.5)) gqI
  if s then add c e else sub c e

/-- Whether the first `n` intervals of `cells` are accepted. -/
def allAccepted (cells : Array Interval) (n : UInt64) : Bool :=
  LeanExe.loop n true fun i ok => ok && cells[i.toNat]!.status == 0

/-- The node enclosures of the mesh `xs`: at indices `2i` and `2i + 1` the intervals of the first and
the second node of cell `i`; status 0 when every one is accepted, 1 with empty arrays otherwise, and
3 with empty arrays unless `xs` holds at least one finite point and its points are in order. -/
def gaussNodes (xs : Array Float) : IntervalVec :=
  let m := xs.size.toUInt64
  if validNodes xs xs[(0 : UInt64).toNat]! xs[(m - 1).toNat]! then
    let n := m - 1
    let ns := LeanExe.build (2 * n) fun j =>
      gaussNode xs[(j / 2).toNat]! xs[(j / 2 + 1).toNat]! (j % 2 == 1)
    if allAccepted ns (2 * n) then
      ⟨0, LeanExe.build (2 * n) fun j => ns[j.toNat]!.lo,
        LeanExe.build (2 * n) fun j => ns[j.toNat]!.hi⟩
    else ⟨1, #[], #[]⟩
  else ⟨3, #[], #[]⟩

/-- An interval of the mean of a number of `[l1, h1]` and a number of `[l2, h2]`. -/
def average (l1 h1 l2 h2 : Float) : Interval := mul (add ⟨0, l1, h1⟩ ⟨0, l2, h2⟩) (point 0.5)

/-- The average of the intervals of cell `i`'s two nodes. -/
def cellAverage (flo fhi : Array Float) (i : UInt64) : Interval :=
  average flo[(2 * i).toNat]! fhi[(2 * i).toNat]! flo[(2 * i + 1).toNat]! fhi[(2 * i + 1).toNat]!

/-- An upper bound of `m (y - x)⁵ / 4320`, the remainder of the rule on the cell `[x, y]` for
`|f⁗| ≤ m`, each operation rounded to nearest and moved one step up; status 1 when a value leaves
the finite range. -/
def cellGauss (x y m : Float) : Checked :=
  let d := outSub true y x
  let d2 := outMul true d.value d.value
  let d4 := outMul true d2.value d2.value
  let d5 := outMul true d4.value d.value
  let p := outMul true m d5.value
  let q := outMul true p.value c4320
  if d.status == 0 && d2.status == 0 && d4.status == 0 && d5.status == 0 && p.status == 0 &&
      q.status == 0 then q
  else ⟨1, 0.0⟩

/-- An upper bound of the sum of the remainders of the first `n` cells, each addition rounded to
nearest and moved one step up, from 0. -/
def gaussRemainder (xs m4 : Array Float) (n : UInt64) : Checked :=
  LeanExe.loop n (⟨0, 0.0⟩ : Checked) fun i s =>
    let q := cellGauss xs[i.toNat]! xs[(i + 1).toNat]! m4[i.toNat]!
    if s.status == 0 && q.status == 0 then outAdd true s.value q.value else ⟨1, 0.0⟩

/-- Whether `xs` is a mesh of `[a, b]` with `m4.size` cells, `flo` and `fhi` hold a finite, ordered
interval for each of the `2 m4.size` nodes, and `m4` holds a finite bound that is not negative for
each cell. -/
def validGauss (xs flo fhi m4 : Array Float) (a b : Float) : Bool :=
  let n := m4.size.toUInt64
  if n < 4294967296 && xs.size.toUInt64 == n + 1 && flo.size.toUInt64 == 2 * n &&
      fhi.size.toUInt64 == 2 * n then
    validNodes xs a b &&
      (LeanExe.loop (2 * n) true fun j ok =>
        ok && (finite flo[j.toNat]! && finite fhi[j.toNat]! && flo[j.toNat]! ≤ fhi[j.toNat]!)) &&
      LeanExe.loop n true fun i ok => ok && (finite m4[i.toNat]! && 0.0 ≤ m4[i.toNat]!)
  else false

/-- An interval of `∫ f` over `[a, b]` for every `f` with four derivatives on each cell of positive
length, continuous on the closed cell, the fourth at most `m4[i]` in magnitude, and the values at
the cell's two nodes in `[flo[2i], fhi[2i]]` and `[flo[2i+1], fhi[2i+1]]`: the weighted sum of the
cells' widths and the averages of their two intervals, widened by an upper bound of
`Σᵢ m4[i] hᵢ⁵ / 4320`.  Status 1 when a width, an average, the remainder, or the sum leaves the
finite range, and status 3 for invalid input. -/
def gaussLegendre2 (xs flo fhi m4 : Array Float) (a b : Float) : Interval :=
  if validGauss xs flo fhi m4 a b then
    let n := m4.size.toUInt64
    let G := LeanExe.build n fun i => cellAverage flo fhi i
    let R := gaussRemainder xs m4 n
    if widthsOk xs n && allAccepted G n && R.status == 0 then
      weightedSum (LeanExe.build n fun i => (cellWidth xs[i.toNat]! xs[(i + 1).toNat]!).lo)
        (LeanExe.build n fun i => (cellWidth xs[i.toNat]! xs[(i + 1).toNat]!).hi)
        (LeanExe.build n fun i => G[i.toNat]!.lo) (LeanExe.build n fun i => G[i.toNat]!.hi)
        R.value
    else ⟨1, 0.0, 0.0⟩
  else ⟨3, 0.0, 0.0⟩

/-- An interval of `∫ p` over `[a, b]` for the polynomial `p(x) = Σₖ c[k] xᵏ` with `|p⁗| ≤ m4[i]` on
each cell: `gaussLegendre2` with the intervals of `p` on the node enclosures that `hornerI`
computes.  Status 1 when an interval is rejected, and status 3 for invalid input. -/
def gaussPolynomial (c xs m4 : Array Float) (a b : Float) : Interval :=
  let n := m4.size.toUInt64
  if n < 4294967296 && xs.size.toUInt64 == n + 1 && validNodes xs a b && coeffsFinite c &&
      LeanExe.loop n true (fun i ok => ok && (finite m4[i.toNat]! && 0.0 ≤ m4[i.toNat]!)) then
    let V := LeanExe.build (2 * n) fun j =>
      hornerI c (gaussNode xs[(j / 2).toNat]! xs[(j / 2 + 1).toNat]! (j % 2 == 1))
    if allAccepted V (2 * n) then
      gaussLegendre2 xs (LeanExe.build (2 * n) fun j => V[j.toNat]!.lo)
        (LeanExe.build (2 * n) fun j => V[j.toNat]!.hi) m4 a b
    else ⟨1, 0.0, 0.0⟩
  else ⟨3, 0.0, 0.0⟩

end Library.Numerics.Integration.Gauss
