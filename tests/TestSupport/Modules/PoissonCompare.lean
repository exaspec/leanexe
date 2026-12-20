module

public import Library.Numerics.Poisson.Comparison.Program
public import TestSupport.Host

@[expose] public section

/-! The inputs of the verified compiler's cases of the comparison checker, and the case lines that
native Lean computes for them. -/

namespace Library.Numerics.Poisson.Comparison.Cases

open TestSupport.Host

/-- A case: the enclosures of the forcing and of the candidate's second derivative on the cells,
the enclosures of the candidate at the nodes, and the proposals. -/
structure Case where
  aLo : List Float
  aHi : List Float
  dLo : List Float
  dHi : List Float
  vLo : List Float
  vHi : List Float
  lo : List Float
  up : List Float

/-- `c · i (m - i) / m²` at the nodes `i / m`. -/
def nodes (m : Nat) (c : Float) : List Float :=
  (List.range (m + 1)).map fun i =>
    c * ((i * (m - i)).toUInt64.toFloat / (m * m).toUInt64.toFloat)

/-- The forcing 2 on `m` cells with the candidate `(1 + q) x (1 - x)` and the proposals
`(1 ± η) x (1 - x)` at the nodes. -/
def family (m : Nat) (q η : Float) : Case :=
  ⟨List.replicate m 2.0, List.replicate m 2.0, List.replicate m (-2.0 * (1.0 + q)),
    List.replicate m (-2.0 * (1.0 + q)), nodes m (1.0 + q), nodes m (1.0 + q), nodes m (1.0 - η),
    nodes m (1.0 + η)⟩

/-- `2^-20`. -/
def eta : Float := 0.00000095367431640625

/-- The family with `q = 1 / 16` on every mesh of `2^k` cells for `k` from 0 to 10, and on meshes
whose step is not a binary64 number. -/
def meshes : List Case :=
  ([1, 2, 4, 8, 16, 32, 64, 128, 256, 512, 1024, 3, 5, 7, 100].map fun m => family m 0.0625 eta)

/-- A bound above `1 / 50`, exact proposals that only an equality would confirm, a negative
candidate's error, and the interval example of `Example.lean`. -/
def examples : List Case :=
  [family 1 0.125 eta, family 4 0.125 eta, family 64 0.125 eta, family 4 0.0625 0.0,
    family 8 (-0.0625) eta,
    ⟨[-2.03125, -2.0625, -2.09375, -2.125], [-2.0, -2.03125, -2.0625, -2.09375],
      [1.96875, 2.0, 2.03125, 2.0625], [2.0, 2.03125, 2.0625, 2.09375],
      [-9.313225746154785e-10, -0.18945312593132257, -0.2539062509313226, -0.19140625093132257,
        -9.313225746154785e-10],
      [9.313225746154785e-10, -0.18945312406867743, -0.2539062490686774, -0.19140624906867743,
        9.313225746154785e-10],
      [0.0, -0.19384774565696716, -0.25976574420928955, -0.19580087065696716, 0.0],
      [0.0, -0.19091787934303284, -0.25585925579071045, -0.19287100434303284, 0.0]⟩]

/-- The main example of `Example.lean` on four cells. -/
def base : Case := family 4 0.0625 eta

/-- The main example with other proposals. -/
def proposals (l u : List Float) : Case := { base with lo := l, up := u }

/-- One change to the main example each: an interior proposal of `U` below the solution, proposals
that break the boundary inequality at either end, candidates with the values `2^-7` and `5 / 256` at
0, an interior proposal of `L` above the solution, overflows in a second difference and in `B`,
the two sides of the exact threshold, and overflows at an interior node and in `R`. -/
def edges : List Case :=
  [{ base with up := [0.0, 0.18750017881393433, 0.24999988079071045, 0.18750017881393433, 0.0] },
    proposals [0.0009765625, 0.18749982118606567, 0.2499997615814209, 0.18749982118606567, 0.0]
      [0.001953125, 0.18750017881393433, 0.2500002384185791, 0.18750017881393433, 0.0],
    proposals [0.0, 0.18749982118606567, 0.2499997615814209, 0.18749982118606567, -0.001953125]
      [0.0, 0.18750017881393433, 0.2500002384185791, 0.18750017881393433, -0.0009765625],
    { base with vLo := [0.0078125, 0.205078125, 0.26953125, 0.201171875, 0.0]
                vHi := [0.0078125, 0.205078125, 0.26953125, 0.201171875, 0.0] },
    { base with vLo := [0.01953125, 0.19921875, 0.265625, 0.19921875, 0.0]
                vHi := [0.01953125, 0.19921875, 0.265625, 0.19921875, 0.0] },
    proposals [0.0, 0.18749982118606567, 0.25000011920928955, 0.18749982118606567, 0.0]
      [0.0, 0.18750017881393433, 0.2500002384185791, 0.18750017881393433, 0.0],
    ⟨[0.0, 0.0], [0.0, 0.0], [0.0, 0.0], [0.0, 0.0], [0.0, 0.0, 0.0], [0.0, 0.0, 0.0],
      [0.0, 0.0, 0.0], [0.0, 1.7e308, 0.0]⟩,
    ⟨[0.0], [0.0], [0.0], [1.7e308], [0.0, 0.0], [1.7e308, 0.0], [0.0, 0.0], [0.0, 0.0]⟩,
    ⟨[0.0], [0.0], [0.0], [0.0], [0.01999999999999999, 0.0], [0.01999999999999999, 0.0],
      [0.0, 0.0], [0.0, 0.0]⟩,
    ⟨[0.0], [0.0], [0.0], [0.0], [0.019999999999999993, 0.0], [0.019999999999999993, 0.0],
      [0.0, 0.0], [0.0, 0.0]⟩,
    ⟨[0.0, 0.0], [1.7e308, 1.7e308], [0.0, 0.0], [0.0, 0.0], [0.0, 0.0, 0.0], [0.0, 0.0, 0.0],
      [0.0, 0.0, 0.0], [0.0, 0.0, 0.0]⟩,
    ⟨[0.0], [1.7e308], [0.0], [1.7e308], [0.0, 0.0], [0.0, 0.0], [0.0, 0.0], [0.0, 0.0]⟩,
    ⟨[-0.0], [0.0], [-0.0], [0.0], [-0.0, -0.0], [0.0, 0.0], [-0.0, -0.0], [-0.0, -0.0]⟩,
    ⟨[5e-324], [5e-324], [-5e-324], [5e-324], [-5e-324, 0.0], [5e-324, 0.0], [-5e-324, 0.0],
      [5e-324, 0.0]⟩,
    ⟨[1e300, 1e300], [1e300, 1e300], [0.0, 0.0], [0.0, 0.0], [0.0, 0.0, 0.0], [0.0, 0.0, 0.0],
      [0.0, 0.0, 0.0], [0.0, 1e300, 0.0]⟩]

/-- Invalid arrays of each kind: no cell, each array of the wrong size, a nonfinite word in each
array, each pair out of order, and each boundary inequality broken. -/
def invalid : List Case :=
  [⟨[], [], [], [], [0.0], [0.0], [0.0], [0.0]⟩,
    { base with aLo := [2.0, 2.0, 2.0] }, { base with aHi := [2.0, 2.0, 2.0] },
    { base with dLo := [-2.125, -2.125, -2.125, -2.125, -2.125] },
    { base with dHi := [-2.125, -2.125, -2.125] },
    { base with vLo := [0.0, 0.19921875, 0.265625, 0.19921875] },
    { base with vHi := [0.0, 0.19921875, 0.265625, 0.19921875, 0.0, 0.0] },
    { base with lo := [0.0, 0.0, 0.0, 0.0] }, { base with up := [0.0, 0.0, 0.0, 0.0, 0.0, 0.0] },
    { base with aLo := [2.0, nan, 2.0, 2.0] }, { base with aHi := [2.0, 2.0, inf, 2.0] },
    { base with dLo := [-inf, -2.125, -2.125, -2.125] },
    { base with dHi := [-2.125, -2.125, -2.125, nan] },
    { base with vLo := [0.0, nan, 0.265625, 0.19921875, 0.0] },
    { base with vHi := [0.0, 0.19921875, inf, 0.19921875, 0.0] },
    { base with lo := [0.0, 0.18749982118606567, -inf, 0.18749982118606567, 0.0] },
    { base with up := [0.0, 0.18750017881393433, 0.2500002384185791, nan, 0.0] },
    { base with aLo := [2.0, 2.5, 2.0, 2.0] }, { base with dHi := [-2.125, -2.25, -2.125, -2.125] },
    { base with vLo := [0.0, 0.25, 0.265625, 0.19921875, 0.0] },
    { base with lo := [0.0, 0.2, 0.2499997615814209, 0.18749982118606567, 0.0] },
    proposals [-0.001953125, 0.18749982118606567, 0.2499997615814209, 0.18749982118606567, 0.0]
      [-0.0009765625, 0.18750017881393433, 0.2500002384185791, 0.18750017881393433, 0.0],
    proposals [0.0, 0.18749982118606567, 0.2499997615814209, 0.18749982118606567, 0.0009765625]
      [0.0, 0.18750017881393433, 0.2500002384185791, 0.18750017881393433, 0.001953125]]

/-- The cases: the family on every mesh of `2^k` cells for `k` from 0 to 10 and on three meshes
of other sizes, the bound above `1 / 50`, exact proposals, a negative candidate's error, the
interval example, the changes of the main example, signed zeros, subnormal words, an overflow at a
node, and invalid arrays of each kind. -/
def cases : List Case := meshes ++ examples ++ edges ++ invalid

/-- The blocks that a call leaves allocated and the most it allocates: the host's eight arrays,
since the call allocates nothing. -/
def stats (_ : Case) : String := "|8|8"

/-- The case lines of the module `libpoissoncmp`. -/
def lines : IO Unit := do
  for c in cases do
    let r := poissonCompare c.aLo.toArray c.aHi.toArray c.dLo.toArray c.dHi.toArray c.vLo.toArray
      c.vHi.toArray c.lo.toArray c.up.toArray
    line "libpoissoncmp" "poissonCompare" "list:i64,i64,f64,f64,f64"
      [arrF c.aLo, arrF c.aHi, arrF c.dLo, arrF c.dHi, arrF c.vLo, arrF c.vHi, arrF c.lo,
        arrF c.up]
      s!"{r.status} {r.node} {r.bound.toBits} {r.nodal.toBits} {r.residual.toBits}{stats c}"

end Library.Numerics.Poisson.Comparison.Cases
