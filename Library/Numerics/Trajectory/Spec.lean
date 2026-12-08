module

public import Library.Numerics.Polynomial.Spec
public import Mathlib.Analysis.Calculus.Deriv.Basic

@[expose] public section

/-!
The specification of the trajectory checker.  `Solves F u T` states that `u` solves `u' = F(u)`
on `[0, T]`, with one-sided derivatives at the ends.  `piece c n k` is the candidate's polynomial
on segment `k`, in the local time `s` of that segment.  `Valid` is the input predicate, and
`Certified` the claim about a result: its status, the number of its bounds, and, for each bound
`E[k]`, that a solution exists on `[0, (k + 1) h]` from every initial value in `[lo, hi]` and that
every such solution stays within `E[k]` of the candidate on segment `k`, that is at the times
`k h + s` with `s ∈ [0, h]`.
-/

namespace Library.Numerics.Trajectory

open CodeLib.IEEE64 (value Finite)
open Library.Numerics.Polynomial (poly)

/-- `u` solves `u' = F(u)` on `[0, T]`: at every `t` of `[0, T]` its derivative within `[0, T]`
is `F(u t)`. -/
def Solves (F : Polynomial ℝ) (u : ℝ → ℝ) (T : ℝ) : Prop :=
  ∀ t ∈ Set.Icc 0 T, HasDerivWithinAt u (F.eval (u t)) (Set.Icc 0 T) t

/-- The candidate's polynomial on segment `k`: the values of `c[k n], …, c[k n + n - 1]` as the
coefficients of `s^0, …, s^(n-1)`. -/
noncomputable def piece (c : Array Float) (n k : ℕ) : Polynomial ℝ :=
  ∑ i ∈ Finset.range n, Polynomial.C (value c[k * n + i]!.toBits) * Polynomial.X ^ i

/-- The input predicate: `n > 0`, a nonempty `c` whose length is a multiple of `n`, finite
coefficients, a finite `h > 0`, finite `lo ≤ hi`, and a finite radius `rad > 0`. -/
def Valid (f c : Array Float) (n : UInt64) (h lo hi rad : Float) : Prop :=
  0 < n.toNat ∧ 0 < c.size ∧ c.size % n.toNat = 0 ∧ (∀ x ∈ f, Finite x.toBits) ∧
    (∀ x ∈ c, Finite x.toBits) ∧ Finite h.toBits ∧ 0 < value h.toBits ∧ Finite lo.toBits ∧
    Finite hi.toBits ∧ value lo.toBits ≤ value hi.toBits ∧ Finite rad.toBits ∧
    0 < value rad.toBits

/-- The claim about the bound `e` of segment `k`.  The bound is finite, at least 0, and below
`rad`.  From every initial value in `[lo, hi]` a solution of `u' = F(u)` on `[0, (k + 1) h]`
exists, and every such solution lies within `e` of the polynomial of segment `k` at each time
`k h + s` with `s ∈ [0, h]`. -/
def SegmentClaim (f c : Array Float) (n : ℕ) (h lo hi rad : Float) (k : ℕ) (e : Float) : Prop :=
  Finite e.toBits ∧ 0 ≤ value e.toBits ∧ value e.toBits < value rad.toBits ∧
    (∀ x0 ∈ Set.Icc (value lo.toBits) (value hi.toBits),
      ∃ u : ℝ → ℝ, u 0 = x0 ∧ Solves (poly f) u ((k + 1) * value h.toBits)) ∧
    ∀ u : ℝ → ℝ, Solves (poly f) u ((k + 1) * value h.toBits) →
      u 0 ∈ Set.Icc (value lo.toBits) (value hi.toBits) →
      ∀ s ∈ Set.Icc 0 (value h.toBits),
        |u (k * value h.toBits + s) - (piece c n k).eval s| ≤ value e.toBits

/-- The claim about a result `(status, E)` of the checker on `f`, `c`, `n`, `h`, `[lo, hi]`, and
`rad`.  The status is 0, 1, or 2.  It is 1 exactly when the input fails `Valid`, and then `E` is
empty.  With status 0, `E` has a bound for each of the `c.size / n` segments, and with status 2
fewer.  Each bound `E[k]` meets `SegmentClaim` for segment `k`. -/
def Certified (f c : Array Float) (n : UInt64) (h lo hi rad : Float) (status : UInt64)
    (E : Array Float) : Prop :=
  (status = 0 ∨ status = 1 ∨ status = 2) ∧
    (status = 1 ↔ ¬Valid f c n h lo hi rad) ∧
    (status = 1 → E.size = 0) ∧
    (status = 0 → E.size = c.size / n.toNat) ∧
    (status = 2 → E.size < c.size / n.toNat) ∧
    E.size ≤ c.size / n.toNat ∧
    ∀ k < E.size, SegmentClaim f c n.toNat h lo hi rad k E[k]!

end Library.Numerics.Trajectory
