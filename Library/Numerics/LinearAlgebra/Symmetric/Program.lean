module

public import Library.Numerics.Interval.Functions
public import LeanExe.Dialect.Loop
public import LeanExe.Dialect.Build

@[expose] public section

namespace Library.Numerics.LinearAlgebra.Symmetric
open Library.Numerics.Interval

/-- The state of the elimination: a status, the matrix `a` of `d·d` intervals in row-major order,
the right-hand side `r` of `d` intervals, and the sum of `r_k² / p_k` over the steps so far.
Status 1 marks a pivot that is rejected or not shown above zero. -/
structure Elim where
  status : UInt64
  a : Array Interval
  r : Array Interval
  acc : Interval
  deriving Inhabited

/-- Step `k` of the elimination: with the pivot `p = a[k·d + k]` accepted and above zero, it
subtracts `(a[i·d + k] / p) · a[j·d + k]` from `a[i·d + j]` and `(a[i·d + k] / p) · r[k]` from
`r[i]` for `i, j > k`, and adds `r[k]² / p` to the sum. -/
def elimStep (d k : UInt64) (e : Elim) : Elim :=
  if e.status == 0 then
    let p := e.a[(k * d + k).toNat]!
    if p.status == 0 && 0.0 < p.lo then
      ⟨0,
        LeanExe.build (d * d) fun t =>
          if k < t / d && k < t % d then
            sub e.a[t.toNat]! (mul (div e.a[(t / d * d + k).toNat]! p) e.a[(t % d * d + k).toNat]!)
          else e.a[t.toNat]!,
        LeanExe.build d fun i =>
          if k < i then sub e.r[i.toNat]! (mul (div e.a[(i * d + k).toNat]! p) e.r[k.toNat]!)
          else e.r[i.toNat]!,
        add e.acc (div (sq e.r[k.toNat]!) p)⟩
    else ⟨1, e.a, e.r, e.acc⟩
  else e

/-- Eliminate a leading block only. Check the saved intervals before
consuming the remaining block, since status tracks only failed pivots. -/
def reduceBlock (d m : UInt64) (e : Elim) : Elim :=
  if m ≤ d && d ≤ 64 && e.a.size.toUInt64 == d * d && e.r.size.toUInt64 == d then
    LeanExe.loop m e fun k a => elimStep d k a
  else ⟨1, e.a, e.r, e.acc⟩

end Library.Numerics.LinearAlgebra.Symmetric
