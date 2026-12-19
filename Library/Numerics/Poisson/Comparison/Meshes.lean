module

public import Library.Numerics.Poisson.Comparison.Program
import all Init.Data.Nat.Fold
import all Init.Data.BitVec.BasicAux

@[expose] public section

/-!
The main example of `Example.lean` on every mesh of `m = 2^k` cells for `k` from 0 to 8: the
forcing 2, the candidate `(17 / 16) x (1 - x)`, and the proposals `(1 ± 2^-20) x (1 - x)` at the
nodes `i / m`, all exact in binary64 for these meshes.  The kernel evaluates the checker on each
mesh and finds status 0; the theorems state only the status, and the family's check in
`tests/poissoncmp/check.py` prints the bounds, which for even `m` lie within rounding of
`1 / 64 + 2^-22 + 1 / (64 m²)`.  The arrays are built from lists, whose structural recursion
the kernel reduces.  With two Lean threads, the evaluation for `m = 256` took 81 s at a peak
resident size of 15 GB.
-/

namespace Library.Numerics.Poisson.Comparison.Meshes

open Library.Numerics.Poisson.Comparison

/-- `i (m - i) / m²` in binary64. -/
def nodeShape (m i : Nat) : Float :=
  (i * (m - i)).toUInt64.toFloat / (m * m).toUInt64.toFloat

/-- The words `c · i (m - i) / m²` at the nodes `0, …, m`. -/
def nodes (m : Nat) (c : Float) : Array Float :=
  ((List.range (m + 1)).map fun i => c * nodeShape m i).toArray

/-- The words `x` on each of `m` cells. -/
def cells (m : Nat) (x : Float) : Array Float := (List.replicate m x).toArray

/-- The checker on the main example's family on `m` cells; `1 ± 0.00000095367431640625` is
`1 ± 2^-20`. -/
def run (m : Nat) : Report :=
  poissonCompare (cells m 2.0) (cells m 2.0) (cells m (-2.125)) (cells m (-2.125))
    (nodes m 1.0625) (nodes m 1.0625) (nodes m (1.0 - 0.00000095367431640625))
    (nodes m (1.0 + 0.00000095367431640625))

theorem accepted_1 : (run 1).status = 0 := by decide +kernel
theorem accepted_2 : (run 2).status = 0 := by decide +kernel
theorem accepted_4 : (run 4).status = 0 := by decide +kernel
theorem accepted_8 : (run 8).status = 0 := by decide +kernel
theorem accepted_16 : (run 16).status = 0 := by decide +kernel
theorem accepted_32 : (run 32).status = 0 := by decide +kernel
theorem accepted_64 : (run 64).status = 0 := by decide +kernel
theorem accepted_128 : (run 128).status = 0 := by decide +kernel
theorem accepted_256 : (run 256).status = 0 := by decide +kernel

end Library.Numerics.Poisson.Comparison.Meshes
