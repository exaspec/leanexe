module

public import Library.Numerics.Interval.Relaxation.Program
public import TestSupport.Host

@[expose] public section

/-! The inputs of the verified compiler's cases of the tanh relaxations, and the case lines that
native Lean computes for them. -/

namespace Library.Numerics.Interval.Relaxation.Cases

open TestSupport.Host

/-- The intervals of `tanhRelax`: across 0, a point, the saturated range of either sign, signed
zeros, subnormal ends, magnitudes near `2^500` and the largest finite values, reversed ends, and
NaN or infinite ends. -/
def intervals : List (Float × Float) :=
  [(-1.0, 2.0), (0.0, 0.0), (-0.0, 0.0), (3.0, 25.0), (-30.0, -20.0), (0.5, 0.75),
    (5e-324, 1e-300), (-3e150, 3e150), (-1.7976931348623157e308, 1.7976931348623157e308),
    (2.0, 1.0), (nan, 1.0), (-inf, 0.0), (0.0, inf)]

/-- Proposals for `tanhCheck`: the partition and the four coefficients.  The relaxation of
`tanhRelax` on `[-1, 2]`, with its lower intercept raised by `2^-10`; the chord of `[0, 2]` as an
upper line, which is false; the chord as a lower line with `z` as an upper line, with slack, on 16
cells; repeated nodes; a single node; decreasing nodes; a NaN coefficient; an infinite node; and
no nodes. -/
def proposals : List (List Float × Float × Float × Float × Float) :=
  let r := tanhRelax (-1.0) 2.0
  let t2 := 0.9640275800758169
  [([-1.0, 2.0], r.aL, r.bL, r.aU, r.bU),
    ([-1.0, 2.0], r.aL, r.bL + 0.0009765625, r.aU, r.bU),
    ([0.0, 0.5, 1.0, 1.5, 2.0], 0.0, -1.0, t2 / 2.0, 0.0),
    ((List.range 17).map (fun i => i.toFloat / 8.0), t2 / 2.0 - 1e-9, -1e-9, 1.0, 1e-12),
    ([0.25, 0.25, 0.5, 0.5], 0.0, 0.0, 1.0, 0.0),
    ([1.0], 0.0, 0.0, 0.0, 1.0),
    ([1.0, 0.5], 0.0, -1.0, 0.0, 1.0),
    ([0.0, 1.0], nan, 0.0, 0.0, 1.0),
    ([0.0, inf], 0.0, -1.0, 0.0, 1.0),
    ([], 0.0, -1.0, 0.0, 1.0)]

/-- The case lines of the module `librelax`.  Neither export allocates. -/
def lines : IO Unit := do
  for (l, u) in intervals do
    let r := tanhRelax l u
    line "librelax" "tanhRelax" "list:i64,f64,f64,f64,f64" [fl l, fl u]
      s!"{r.status} {r.aL.toBits} {r.bL.toBits} {r.aU.toBits} {r.bU.toBits}|0|0"
  for (x, aL, bL, aU, bU) in proposals do
    line "librelax" "tanhCheck" "i64" [arrF x, fl aL, fl bL, fl aU, fl bU]
      s!"{tanhCheck x.toArray aL bL aU bU}|1"

end Library.Numerics.Interval.Relaxation.Cases
