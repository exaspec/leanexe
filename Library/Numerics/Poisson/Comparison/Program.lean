module

public import Library.Numerics.Interval.Program
public import LeanExe.Dialect.Loop

@[expose] public section

/-!
A checker of a candidate `v` for `-u'' = a` on `[0, 1]` with zero boundary values, on the uniform
grid of `m` cells with nodes `i / m`.  Its eight arguments are binary64 arrays: `aLo` and `aHi`,
enclosures of `a` on the cells; `dLo` and `dHi`, enclosures of `v''` on the cells; `vLo` and
`vHi`, enclosures of `v` at the `m + 1` nodes; and `lo` and `up`, proposals `L` and `U` for lower
and upper values of the solution at the nodes, from an untrusted solve.  The number of cells `m`
is the size of `aLo`.

The checker validates the sizes, the finiteness, and the order of the arrays and the proposals'
values at the ends, `L 0 ≤ 0 ≤ U 0` and `L m ≤ 0 ≤ U m`.  At each interior node `i` it checks
`2 U i - U (i - 1) - U (i + 1) ≥ (h² / 2)(aHi (i - 1) + aHi i)` and
`2 L i - L (i - 1) - L (i + 1) ≤ (h² / 2)(aLo (i - 1) + aLo i)` with `h = 1 / m` by intervals with
outward rounding: the lower end of the interval of one side must lie at or above the upper end of
the interval of the other.  It then rounds upward `E`, the largest of `vHi i - L i` and
`U i - vLo i`, `R`, the largest of `dHi j + aHi j` and `-dLo j - aLo j`, and the bound
`B = E + R / (8 m²)`, and compares `B` with `1 / 50` exactly.  The status is 0 when `B ≤ 1 / 50`,
1 for invalid arrays, 2 when `B > 1 / 50`, 3 when an outward-rounded step overflows, and 4 when a
comparison at an interior node is not confirmed; `node` names the node of status 3 or 4 from a
comparison, and is 0 otherwise.
-/

namespace Library.Numerics.Poisson.Comparison

open Library.Numerics.Bounds Library.Numerics.Interval

/-- The report: a status, the node of a failed comparison, the bound `B`, the nodal word `E`, and
the residual word `R`. -/
structure Report where
  status : UInt64
  node : UInt64
  bound : Float
  nodal : Float
  residual : Float
  deriving Inhabited

/-- Every word of the array is finite. -/
def comparisonFinite (xs : Array Float) : Bool :=
  LeanExe.loop xs.size.toUInt64 true fun i ok => ok && finite xs[i.toNat]!

/-- `lo[i] ≤ hi[i]` at every index of `lo`. -/
def ordered (lo hi : Array Float) : Bool :=
  LeanExe.loop lo.size.toUInt64 true fun i ok => ok && lo[i.toNat]! ≤ hi[i.toNat]!

/-- `m = aLo.size` is at least 1 and below `2^53`, the four cell arrays have `m` words, and the
four node arrays `m + 1`. -/
def sizesOk (aLo aHi dLo dHi vLo vHi lo up : Array Float) : Bool :=
  let m := aLo.size.toUInt64
  1 ≤ m && m < 9007199254740992 && aHi.size.toUInt64 == m && dLo.size.toUInt64 == m &&
    dHi.size.toUInt64 == m && vLo.size.toUInt64 == m + 1 && vHi.size.toUInt64 == m + 1 &&
    lo.size.toUInt64 == m + 1 && up.size.toUInt64 == m + 1

/-- The input check: the sizes, finite words, ordered pairs, and proposals that bracket 0 at both
ends.  The sizes are tested in their own `if`, before any loop. -/
def inputOk (aLo aHi dLo dHi vLo vHi lo up : Array Float) : Bool :=
  if sizesOk aLo aHi dLo dHi vLo vHi lo up then
    let m := aLo.size.toUInt64
    comparisonFinite aLo && comparisonFinite aHi && comparisonFinite dLo && comparisonFinite dHi &&
      comparisonFinite vLo && comparisonFinite vHi && comparisonFinite lo && comparisonFinite up &&
      ordered aLo aHi && ordered dLo dHi && ordered vLo vHi && ordered lo up &&
      lo[(0 : UInt64).toNat]! ≤ 0.0 &&
      0.0 ≤ up[(0 : UInt64).toNat]! && lo[m.toNat]! ≤ 0.0 && 0.0 ≤ up[m.toNat]!
  else false

/-- An interval of `c / m²`. -/
def gridFactor (m : UInt64) (c : Float) : Interval :=
  div (point c) (mul (point m.toFloat) (point m.toFloat))

/-- An interval of the second difference `2 x_i - x_{i-1} - x_{i+1}`. -/
def secondDiff (xs : Array Float) (i : UInt64) : Interval :=
  sub (sub (add (point xs[i.toNat]!) (point xs[i.toNat]!)) (point xs[(i - 1).toNat]!))
    (point xs[(i + 1).toNat]!)

/-- An interval of `c (g_{i-1} + g_i)` for an interval `c`. -/
def rightSide (c : Interval) (g : Array Float) (i : UInt64) : Interval :=
  mul c (add (point g[(i - 1).toNat]!) (point g[i.toNat]!))

/-- The comparison at the interior node `i`, with an interval `c` of `h² / 2`: 3 when one of the
four intervals is rejected; otherwise 0 when the upper end of the right side of the upper
inequality lies at or below the lower end of the second difference of `U` and the upper end of the
second difference of `L` at or below the lower end of the right side of the lower inequality, and
4 when either test fails. -/
def nodeTest (aLo aHi lo up : Array Float) (c : Interval) (i : UInt64) : UInt64 :=
  let du := secondDiff up i
  let ru := rightSide c aHi i
  let dl := secondDiff lo i
  let rl := rightSide c aLo i
  if du.status == 0 && ru.status == 0 && dl.status == 0 && rl.status == 0 then
    if ru.hi ≤ du.lo && dl.hi ≤ rl.lo then 0 else 4
  else 3

/-- The comparisons at the interior nodes `1, …, m - 1` in order: `(0, 0)` when every test gives 0,
and otherwise the first test's nonzero outcome with its node. -/
def nodesTest (aLo aHi lo up : Array Float) (c : Interval) (m : UInt64) : UInt64 × UInt64 :=
  LeanExe.loop (m - 1) ((0 : UInt64), (0 : UInt64)) fun j s =>
    if s.1 == 0 then
      let k := nodeTest aLo aHi lo up c (j + 1)
      if k == 0 then s else (k, j + 1)
    else s

/-- `E`: the largest of 0, `vHi i - L i`, and `U i - vLo i` over the nodes, each difference rounded
upward, or rejected when a difference overflows. -/
def nodalWord (vLo vHi lo up : Array Float) : Checked :=
  LeanExe.loop vLo.size.toUInt64 ⟨0, 0.0⟩ fun i s =>
    let p := outSub true vHi[i.toNat]! lo[i.toNat]!
    let q := outSub true up[i.toNat]! vLo[i.toNat]!
    if s.status == 0 && p.status == 0 && q.status == 0 then ⟨0, fmax s.value (fmax p.value q.value)⟩
    else rejectedChecked

/-- `R`: the largest of 0, `dHi j + aHi j`, and `-dLo j - aLo j` over the cells, each sum rounded
upward, or rejected when a sum overflows. -/
def residualWord (aLo aHi dLo dHi : Array Float) : Checked :=
  LeanExe.loop aLo.size.toUInt64 ⟨0, 0.0⟩ fun j s =>
    let p := outAdd true dHi[j.toNat]! aHi[j.toNat]!
    let q := outAdd true (-dLo[j.toNat]!) (-aLo[j.toNat]!)
    if s.status == 0 && p.status == 0 && q.status == 0 then ⟨0, fmax s.value (fmax p.value q.value)⟩
    else rejectedChecked

/-- `B`: `e + r c.hi` rounded upward, for an interval `c` of `1 / (8 m²)`, or rejected when a step
overflows. -/
def boundWord (e r : Float) (c : Interval) : Checked :=
  if c.status == 0 then
    let p := outMul true r c.hi
    let b := outAdd true e p.value
    if p.status == 0 && b.status == 0 then b else rejectedChecked
  else rejectedChecked

/-- The largest binary64 number at or below `1 / 50`, with the bits `0x3F947AE147AE147A`; `1 / 50`
itself is not a binary64 number. -/
def tolerance : Float := 0.019999999999999997

/-- `b ≤ 1 / 50` for a finite `b`, decided exactly. -/
def within (b : Float) : Bool := b ≤ tolerance

/-- The checker. -/
def poissonCompare (aLo aHi dLo dHi vLo vHi lo up : Array Float) : Report :=
  if inputOk aLo aHi dLo dHi vLo vHi lo up then
    let m := aLo.size.toUInt64
    let t := nodesTest aLo aHi lo up (gridFactor m 0.5) m
    if t.1 == 0 then
      let e := nodalWord vLo vHi lo up
      let r := residualWord aLo aHi dLo dHi
      if e.status == 0 && r.status == 0 then
        let b := boundWord e.value r.value (gridFactor m 0.125)
        if b.status == 0 then
          if within b.value then ⟨0, 0, b.value, e.value, r.value⟩
          else ⟨2, 0, b.value, e.value, r.value⟩
        else ⟨3, 0, 0.0, 0.0, 0.0⟩
      else ⟨3, 0, 0.0, 0.0, 0.0⟩
    else ⟨t.1, t.2, 0.0, 0.0, 0.0⟩
  else ⟨1, 0, 0.0, 0.0, 0.0⟩

end Library.Numerics.Poisson.Comparison
