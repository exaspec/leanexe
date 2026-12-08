module

public import Library.Numerics.LinearAlgebra.TanhNet.Program
public import TestSupport.Host

@[expose] public section

/-! The inputs of the verified compiler's cases of the networks of affine maps and interval tanh,
and the case lines that native Lean computes for them. -/

namespace Library.Numerics.LinearAlgebra.TanhNet.Cases

open TestSupport.Host
open Library.Numerics.LinearAlgebra.Interval.Affine (IntervalVec)

def two450 : Float := Float.ofBits 0x5C10000000000000
def two511 : Float := Float.ofBits 0x5FE0000000000000

/-- A network of `L` layers of width `n`: weights between -1 and 1 times `g`, biases between -1
and 1, and a box of centers between -10 and 10 and radii of at most `r` times a tenth of them. -/
def net (n L seed : Nat) (g : Float := 1.0) (r : Float := 1.0) :
    List Float × List Float × List Float × List Float × UInt64 × UInt64 :=
  let Ws := (List.range (L * n * n)).map fun e => g * small (seed + 5 * e) / 10.0
  let bs := (List.range (L * n)).map fun i => small (seed + 5 * i + 1) / 10.0
  let c := (List.range n).map fun j => small (seed + 5 * j + 2)
  let w := (List.range n).map fun j => r * (small (seed + 5 * j + 3)).abs / 10.0
  (Ws, bs, List.zipWith (· - ·) c w, List.zipWith (· + ·) c w, n.toUInt64, L.toUInt64)

/-- Rows `G (eᵢ - eᵢ₊₁)` of `L` layers of width `n`, which cancel on a constant input. -/
def cancel (n L : Nat) (G : Float) : List Float × List Float × List Float × List Float × UInt64 × UInt64 :=
  let row := fun e => let i := e % (n * n) / n; let j := e % n
    if j == i then G else if j == (i + 1) % n then -G else 0.0
  ((List.range (L * n * n)).map row, List.replicate (L * n) 0.0, List.replicate n 0.25,
    List.replicate n 0.25, n.toUInt64, L.toUInt64)

/-- The cases: networks of 1 to 8 channels and 1 to 6 layers with interval and point inputs, gains
that saturate tanh, rows that cancel, no layers, no channels, sums of magnitude `2^901`, above the
acceptance condition of the interval affine map's theorem, that all three methods accept, sums of
`2^1023` that error inflation alone rejects, a product that overflows in all three, nonfinite and
reversed elements, arrays whose lengths disagree with the dimensions, and dimensions at their
limits. -/
def cases : List (List Float × List Float × List Float × List Float × UInt64 × UInt64) :=
  [net 1 1 3, net 3 2 7, net 4 4 11 1.0 0.0, net 8 3 17, net 5 6 19 2.0 0.0, net 2 3 23 50.0,
    cancel 4 5 1.0, cancel 3 4 4.0,
    ([2.0], [0.5], [-1.0], [1.0], 1, 1), net 3 0 29, ([], [], [], [], 0, 3),
    ([two450, -two450, two450, two450], [0.0, 0.0], [two450, two450], [two450, two450], 2, 1),
    ([two511, two511, two511, two511], [0.0, 0.0], [-two511, -two511], [two511, two511], 2, 1),
    ([1e200], [0.0], [1e200], [1e200], 1, 1),
    ([0.0 / 0.0], [0.0], [1.0], [1.0], 1, 1), ([1.0], [1.0 / 0.0], [1.0], [1.0], 1, 1),
    ([1.0], [0.0], [2.0], [1.0], 1, 1), ([1.0], [0.0], [1.0], [1.0 / 0.0], 1, 1),
    ([1.0, 2.0], [0.0], [1.0], [1.0], 1, 1), ([1.0], [0.0, 0.0], [1.0], [1.0], 1, 1),
    ([1.0], [0.0], [1.0, 2.0], [1.0], 1, 1), ([], [], [], [], 65536, 0),
    ([], [], [], [], 0, 4294967296)]

def out (r : IntervalVec) : String :=
  s!"{r.status} {arrOut (r.lo.toList.map Float.toBits)} {arrOut (r.hi.toList.map Float.toBits)}"

/-- The case lines of the module `liblinalgtanhnet`: the result, the four input arrays and the two
output arrays that stay allocated, and the allocations of each layer besides them. -/
def lines : IO Unit := do
  for (Ws, bs, lo, hi, n, L) in cases do
    let args := [arrF Ws, arrF bs, arrF lo, arrF hi, u n, u L]
    let k := if L < 4294967296 then L.toNat else 0
    line "liblinalgtanhnet" "netOutward" "list:i64,array-u64,array-u64" args
      s!"{out (netOutward Ws.toArray bs.toArray lo.toArray hi.toArray n L)}|6|{6 + 8 * k}"
    line "liblinalgtanhnet" "netInflated" "list:i64,array-u64,array-u64" args
      s!"{out (netInflated Ws.toArray bs.toArray lo.toArray hi.toArray n L)}|6|{6 + 8 * k}"
    line "liblinalgtanhnet" "netMidRad" "list:i64,array-u64,array-u64" args
      s!"{out (netMidRad Ws.toArray bs.toArray lo.toArray hi.toArray n L)}|6|{6 + 14 * k}"

end Library.Numerics.LinearAlgebra.TanhNet.Cases
