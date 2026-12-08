module

public import Library.Numerics.Interval.Relaxation.Program
public import Library.Numerics.Interval.Proof
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

@[expose] public section

/-!
The specification of the tanh relaxations.  `Relaxes l u aL bL aU bU` states the global
inequality `aL z + bL ≤ tanh z ≤ aU z + bU` at every real `z` of `[l, u]`, the property that
activation relaxations need on the interval of a preactivation (Hsiang, George, and Anandkumar,
arXiv:2611.09038v1, Appendix D.3).  A partition for `tanhCheck` is an array of finite nodes in
nondecreasing order, and the inequality is checked on the interval from its first to its last node.
-/

namespace Library.Numerics.Interval.Relaxation

open CodeLib.IEEE64 (value Finite)

/-- `aL z + bL ≤ tanh z ≤ aU z + bU` for every `z` of `[l, u]`. -/
def Relaxes (l u aL bL aU bU : ℝ) : Prop :=
  ∀ z, l ≤ z → z ≤ u → aL * z + bL ≤ Real.tanh z ∧ Real.tanh z ≤ aU * z + bU

/-- Valid input of `tanhCheck`: at least 2 and fewer than `2^29` finite nodes in nondecreasing
order and four finite coefficients. -/
def ValidCheck (x : Array Float) (aL bL aU bU : Float) : Prop :=
  2 ≤ x.size ∧ x.size < 2 ^ 29 ∧ Finite aL.toBits ∧ Finite bL.toBits ∧ Finite aU.toBits ∧
    Finite bU.toBits ∧ (∀ i < x.size, Finite x[i]!.toBits) ∧
    ∀ i, i + 1 < x.size → value x[i]!.toBits ≤ value x[i + 1]!.toBits

/-- What `tanhCheck` returns on a partition `x` and coefficients `aL`, `bL`, `aU`, `bU`: 0, 2, or
3, with 3 exactly for invalid input; status 0 certifies the relaxation on `[x₀, x_k]`.  Status 2
means that the check did not certify the proposal, either because the proposal is false or because
the enclosures on a cell are too wide to certify it; it is no proof that the proposal is false. -/
def TanhCheckSpec (x : Array Float) (aL bL aU bU : Float) (s : UInt64) : Prop :=
  (s = 0 ∨ s = 2 ∨ s = 3) ∧ (s = 3 ↔ ¬ValidCheck x aL bL aU bU) ∧
    (s = 0 → ValidCheck x aL bL aU bU ∧
      Relaxes (value x[0]!.toBits) (value x[x.size - 1]!.toBits) (value aL.toBits)
        (value bL.toBits) (value aU.toBits) (value bU.toBits))

/-- What `tanhRelax` returns on `l` and `u`: status 0, 1, or 3, with 3 exactly unless `l` and `u`
are finite with `l ≤ u`.  An accepted result has finite coefficients and two parallel lines whose
slope is at most `tanh' z = 1 - tanh² z` at every `z` of `[l, u]` and which relax `tanh` on
`[l, u]`.  Finite `l ≤ u` of magnitude at most `2^500` give status 0.  The relation states no
tightness: the lines `z ↦ -1` and `z ↦ 1` meet it. -/
def TanhRelaxSpec (l u : Float) (R : Relax) : Prop :=
  (R.status = 0 ∨ R.status = 1 ∨ R.status = 3) ∧
    (R.status = 3 ↔ ¬(Finite l.toBits ∧ Finite u.toBits ∧ value l.toBits ≤ value u.toBits)) ∧
    (R.status = 0 →
      Finite R.aL.toBits ∧ Finite R.bL.toBits ∧ Finite R.bU.toBits ∧ R.aU = R.aL ∧
        (∀ z, value l.toBits ≤ z → z ≤ value u.toBits → value R.aL.toBits ≤ 1 - Real.tanh z ^ 2) ∧
        Relaxes (value l.toBits) (value u.toBits) (value R.aL.toBits) (value R.bL.toBits)
          (value R.aU.toBits) (value R.bU.toBits)) ∧
    (Finite l.toBits → Finite u.toBits → value l.toBits ≤ value u.toBits →
      |value l.toBits| ≤ 2 ^ 500 → |value u.toBits| ≤ 2 ^ 500 → R.status = 0)

end Library.Numerics.Interval.Relaxation
