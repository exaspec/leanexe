module

public import Library.Numerics.Poisson.Comparison.Program
public import Library.Numerics.Poisson.Comparison.Real
public import CodeLib.IEEE64.Roundoff

@[expose] public section

/-!
The specification of the comparison checker.  Every word is its exact real value through
`CodeLib.IEEE64.value`, and `m` is the size of `aLo`, the number of cells of the uniform grid of
`[0, 1]`, whose nodes are `i / m`.

`Valid` states the arrays that the checker accepts.  `Enclosures` states what the cell and node
arrays mean for a forcing `a` and a candidate `v`; the proposals `lo` and `up` mean nothing beyond
their values.  `Comparisons` states the two comparison inequalities over the exact values.
`Accepted` and `Confirmed` name the two parts of the outward-rounded test at an interior node: the
four intervals that it computes are accepted, and their ends confirm both inequalities.
`WordsAccepted` states that the outward-rounded steps of `E`, `R`, and `B` are accepted.
`CompareSpec` partitions the statuses by these tests and states, on status 0 or 2, the words'
equations with the checked calculation, the comparison inequalities, the bounds `E* ≤ E`,
`R* ≤ R`, and `E + R / (8 m²) ≤ B`, the enclosure of every solution, and the exact comparison of
`B` with `1 / 50`.
-/

namespace Library.Numerics.Poisson.Comparison

open Set
open CodeLib.IEEE64 (value Finite)
open Library.Numerics.Bounds Library.Numerics.Interval

/-- The exact value of word `i` of an array; past the end, the value of the default word 0. -/
noncomputable def val (xs : Array Float) (i : ℕ) : ℝ := value xs[i]!.toBits

/-- The arrays that the checker accepts, with `m = aLo.size`: at least one and fewer than `2^53`
cells, so that `m` converts to binary64 exactly; `m` words in `aHi`, `dLo`, and `dHi` and `m + 1`
in `vLo`, `vHi`, `lo`, and `up`; finite words; `aLo ≤ aHi`, `dLo ≤ dHi`, `vLo ≤ vHi`, and
`lo ≤ up` at each index; and proposals that bracket 0 at both ends. -/
def Valid (aLo aHi dLo dHi vLo vHi lo up : Array Float) : Prop :=
  1 ≤ aLo.size ∧ aLo.size < 2 ^ 53 ∧ aHi.size = aLo.size ∧ dLo.size = aLo.size ∧
    dHi.size = aLo.size ∧ vLo.size = aLo.size + 1 ∧ vHi.size = aLo.size + 1 ∧
    lo.size = aLo.size + 1 ∧ up.size = aLo.size + 1 ∧
    (∀ j < aLo.size, Finite aLo[j]!.toBits ∧ Finite aHi[j]!.toBits ∧ Finite dLo[j]!.toBits ∧
      Finite dHi[j]!.toBits ∧ val aLo j ≤ val aHi j ∧ val dLo j ≤ val dHi j) ∧
    (∀ i ≤ aLo.size, Finite vLo[i]!.toBits ∧ Finite vHi[i]!.toBits ∧ Finite lo[i]!.toBits ∧
      Finite up[i]!.toBits ∧ val vLo i ≤ val vHi i ∧ val lo i ≤ val up i) ∧
    val lo 0 ≤ 0 ∧ 0 ≤ val up 0 ∧ val lo aLo.size ≤ 0 ∧ 0 ≤ val up aLo.size

/-- The functions that the cell and node arrays enclose on the grid of `m = aLo.size` cells:
inside each cell `j`, `aLo j ≤ a ≤ aHi j` and `dLo j ≤ v'' ≤ dHi j`, with `v` continuous on the
closed cell and twice differentiable inside it; at each node, `vLo i ≤ v (i / m) ≤ vHi i`.  The
forcing needs no regularity, and `v` may have kinks at the nodes.  Enclosures on the closed cells
imply these. -/
structure Enclosures (aLo aHi dLo dHi vLo vHi : Array Float) (a v : ℝ → ℝ) : Prop where
  forcing : ∀ j < aLo.size, ∀ x ∈ Ioo ((j : ℝ) / aLo.size) (((j : ℝ) + 1) / aLo.size),
    val aLo j ≤ a x ∧ a x ≤ val aHi j
  regular : ∀ j < aLo.size, RegularOn ((j : ℝ) / aLo.size) (((j : ℝ) + 1) / aLo.size) v
  second : ∀ j < aLo.size, ∀ x ∈ Ioo ((j : ℝ) / aLo.size) (((j : ℝ) + 1) / aLo.size),
    val dLo j ≤ deriv (deriv v) x ∧ deriv (deriv v) x ≤ val dHi j
  nodes : ∀ i ≤ aLo.size,
    val vLo i ≤ v ((i : ℝ) / aLo.size) ∧ v ((i : ℝ) / aLo.size) ≤ val vHi i

/-- The comparison inequalities at every interior node `i`, over the exact values, with
`h = 1 / m`: `2 U i - U (i - 1) - U (i + 1) ≥ (h² / 2)(aHi (i - 1) + aHi i)` and
`2 L i - L (i - 1) - L (i + 1) ≤ (h² / 2)(aLo (i - 1) + aLo i)`. -/
def Comparisons (aLo aHi lo up : Array Float) : Prop :=
  ∀ i, 0 < i → i < aLo.size →
    (1 / (aLo.size : ℝ)) ^ 2 / 2 * (val aHi (i - 1) + val aHi i) ≤
        2 * val up i - val up (i - 1) - val up (i + 1) ∧
      2 * val lo i - val lo (i - 1) - val lo (i + 1) ≤
        (1 / (aLo.size : ℝ)) ^ 2 / 2 * (val aLo (i - 1) + val aLo i)

/-- The four intervals of the outward-rounded test at node `i` are accepted: the second
differences of `up` and `lo` and the two right sides with the interval `gridFactor m 0.5` of
`h² / 2`.  The interval library rejects an interval when one of its outward-rounded steps is
rejected, which `Library.Numerics.Bounds.endpoint` does when the rounded result or the next
binary64 number outward is not finite; no theorem of this family states that the steps of a test
on valid arrays are rejected only in that way. -/
def Accepted (aLo aHi lo up : Array Float) (i : ℕ) : Prop :=
  (secondDiff up (UInt64.ofNat i)).status = 0 ∧
    (rightSide (gridFactor aLo.size.toUInt64 0.5) aHi (UInt64.ofNat i)).status = 0 ∧
    (secondDiff lo (UInt64.ofNat i)).status = 0 ∧
    (rightSide (gridFactor aLo.size.toUInt64 0.5) aLo (UInt64.ofNat i)).status = 0

/-- The ends of the four intervals at node `i` confirm both inequalities. -/
def Confirmed (aLo aHi lo up : Array Float) (i : ℕ) : Prop :=
  (rightSide (gridFactor aLo.size.toUInt64 0.5) aHi (UInt64.ofNat i)).hi ≤
      (secondDiff up (UInt64.ofNat i)).lo ∧
    (secondDiff lo (UInt64.ofNat i)).hi ≤
      (rightSide (gridFactor aLo.size.toUInt64 0.5) aLo (UInt64.ofNat i)).lo

/-- `k` is the first interior node whose test does not pass. -/
def FirstFailure (aLo aHi lo up : Array Float) (k : ℕ) : Prop :=
  0 < k ∧ k < aLo.size ∧ ¬(Accepted aLo aHi lo up k ∧ Confirmed aLo aHi lo up k) ∧
    ∀ i, 0 < i → i < k → Accepted aLo aHi lo up i ∧ Confirmed aLo aHi lo up i

/-- The test passes at every interior node. -/
def AllConfirmed (aLo aHi lo up : Array Float) : Prop :=
  ∀ i, 0 < i → i < aLo.size → Accepted aLo aHi lo up i ∧ Confirmed aLo aHi lo up i

/-- The outward-rounded steps of `E`, `R`, and `B` are accepted. -/
def WordsAccepted (aLo aHi dLo dHi vLo vHi lo up : Array Float) : Prop :=
  (nodalWord vLo vHi lo up).status = 0 ∧ (residualWord aLo aHi dLo dHi).status = 0 ∧
    (boundWord (nodalWord vLo vHi lo up).value (residualWord aLo aHi dLo dHi).value
      (gridFactor aLo.size.toUInt64 0.125)).status = 0

/-- The conclusion of a computed bound for the eight arrays and the bound `B`: every solution `u`
of `-u'' = a` on `(0, 1)` with zero boundary values, for a forcing `a` and a candidate `v` that
the arrays enclose, lies between the proposals at the nodes and within `B` of `v` on `[0, 1]`. -/
def Certified (aLo aHi dLo dHi vLo vHi lo up : Array Float) (B : ℝ) : Prop :=
  ∀ a u v : ℝ → ℝ, Enclosures aLo aHi dLo dHi vLo vHi a v → Solves 1 a 0 0 u →
    (∀ i ≤ aLo.size, val lo i ≤ u ((i : ℝ) / aLo.size) ∧ u ((i : ℝ) / aLo.size) ≤ val up i) ∧
      ∀ x ∈ Icc (0 : ℝ) 1, |v x - u x| ≤ B

/-- The relation of `poissonCompare`.

The statuses partition the input by the tests: 1 exactly for invalid arrays; 4 exactly when the
first interior node whose test fails has its four intervals accepted, so that only the ends'
comparison failed; 3 exactly when that node has a rejected interval, or when every node passes and
a step of `E`, `R`, or `B` is rejected; and 0 or 2 exactly when every node passes and every step
is accepted.  On valid arrays the report names the first failing node, and its node is 0 when
the arrays are invalid or every node passes.  On statuses 1, 3, and 4 the three words are 0, so a
caller must read the status before the bound.

On status 0 or 2 the three words are finite and are the checked calculation: `E` is
`nodalWord`, `R` is `residualWord`, and `B` is `boundWord E R` with the interval of `1 / (8 m²)`.
The comparison inequalities hold over the exact values; `E` is at least every `vHi i - L i` and
`U i - vLo i`, `R` at least every `dHi j + aHi j` and `-dLo j - aLo j`, and `B` at least
`E + R / (8 m²)`; and the solutions are `Certified` with `B`.  Status 0 means `50 B ≤ 1` and status
2 means `50 B > 1`, exactly. -/
def CompareSpec (aLo aHi dLo dHi vLo vHi lo up : Array Float) (r : Report) : Prop :=
  (r.status = 0 ∨ r.status = 1 ∨ r.status = 2 ∨ r.status = 3 ∨ r.status = 4) ∧
  (r.status = 1 ↔ ¬Valid aLo aHi dLo dHi vLo vHi lo up) ∧
  (r.status = 4 ↔ Valid aLo aHi dLo dHi vLo vHi lo up ∧
    ∃ k, FirstFailure aLo aHi lo up k ∧ Accepted aLo aHi lo up k) ∧
  (r.status = 3 ↔ Valid aLo aHi dLo dHi vLo vHi lo up ∧
    ((∃ k, FirstFailure aLo aHi lo up k ∧ ¬Accepted aLo aHi lo up k) ∨
      (AllConfirmed aLo aHi lo up ∧ ¬WordsAccepted aLo aHi dLo dHi vLo vHi lo up))) ∧
  ((r.status = 0 ∨ r.status = 2) ↔ Valid aLo aHi dLo dHi vLo vHi lo up ∧
    AllConfirmed aLo aHi lo up ∧ WordsAccepted aLo aHi dLo dHi vLo vHi lo up) ∧
  (Valid aLo aHi dLo dHi vLo vHi lo up → ∀ k, FirstFailure aLo aHi lo up k → r.node.toNat = k) ∧
  ((¬Valid aLo aHi dLo dHi vLo vHi lo up ∨ AllConfirmed aLo aHi lo up) → r.node = 0) ∧
  (r.status = 1 ∨ r.status = 3 ∨ r.status = 4 →
    r.bound = 0.0 ∧ r.nodal = 0.0 ∧ r.residual = 0.0) ∧
  ((r.status = 0 ∨ r.status = 2) →
    Finite r.bound.toBits ∧ Finite r.nodal.toBits ∧ Finite r.residual.toBits ∧
    r.nodal = (nodalWord vLo vHi lo up).value ∧
    r.residual = (residualWord aLo aHi dLo dHi).value ∧
    r.bound = (boundWord r.nodal r.residual (gridFactor aLo.size.toUInt64 0.125)).value ∧
    Comparisons aLo aHi lo up ∧
    (∀ i ≤ aLo.size, val vHi i - val lo i ≤ value r.nodal.toBits ∧
      val up i - val vLo i ≤ value r.nodal.toBits) ∧
    (∀ j < aLo.size, val dHi j + val aHi j ≤ value r.residual.toBits ∧
      -val dLo j - val aLo j ≤ value r.residual.toBits) ∧
    value r.nodal.toBits + value r.residual.toBits / (8 * (aLo.size : ℝ) ^ 2) ≤
      value r.bound.toBits ∧
    Certified aLo aHi dLo dHi vLo vHi lo up (value r.bound.toBits)) ∧
  (r.status = 0 → 50 * value r.bound.toBits ≤ 1) ∧
  (r.status = 2 → 1 < 50 * value r.bound.toBits)

end Library.Numerics.Poisson.Comparison
