module

public import Library.Numerics.Poisson.Learned.Program
public import Library.Numerics.Poisson.Comparison.Spec
public import Library.Numerics.Fourier.Fno.Spec
public import Library.Numerics.Poisson.Stability

@[expose] public section

/-!
The specification of the learned operator's checker.  Every word is its exact real value through
`CodeLib.IEEE64.value`.  The forcing is `a(x) = sin 2πx + cos(4πx)/2`, and the prediction `v` is
output channel 0 of the network family's exact continuum model `netMap` with the parameter words
`P` read as exact reals, the kinds `#[0, 1, 0, 2, 0, 1, 0]`, the widths `#[1, 8, 8, 4, 4, 8, 8, 1]`,
the modes `#[0, 0, 0, 16, 0, 0, 0]`, the period 1, the input `a` in every channel, and all seven
layers.  The problem is the Poisson family's `Solves 1 a 0 0`, and `exactSolution` solves it.

`ValidLearned` states the inputs that the checker accepts, with `m = lo.size - 1` cells: 1,177
finite parameter words, `m` a power of two from 1 to 256, proposals of `m + 1` finite words with
`lo ≤ up` that bracket 0 at both ends, and `N` a power of two from 32 to 2048.  `Encloses6` states
that six arrays on `m` cells enclose `a` and `v''` on the cells and `v` at the nodes, in the sense of
the comparison checker's `Enclosures`.

`LearnedSpec`, the master relation, names no definition of this program: the arrays that the
checker passes to the comparison appear under existentials, and the clauses of statuses 3 and 4 use
the comparison checker's tests `FirstFailure` and `Accepted`, which name that checker's interval
steps.  Only status 1 has both directions there; the converses of statuses 0 or 2, 3, and 4, and the
node as a function of the program's own arrays, are clauses of `LearnedCall`.  `LearnedCall`, the relation of the call
theorem, adds the program's own arrays (`enclosures`), its failed steps (`Fails`), both directions
of each status in terms of them and of the comparison checker's tests, and the equation of the
report with `poissonCompare` on those arrays.
-/

namespace Library.Numerics.Poisson.Learned

open CodeLib.IEEE64 (value Finite)
open Library.Numerics.Interval.Jets
open Library.Numerics.Poisson (Solves)
open Library.Numerics.Poisson.Comparison (Report val Enclosures Comparisons Accepted FirstFailure
  AllConfirmed WordsAccepted CompareSpec poissonCompare)

/-- The forcing `a(x) = sin 2πx + cos(4πx)/2`. -/
noncomputable def forcing (x : ℝ) : ℝ :=
  Real.sin (2 * Real.pi * x) + Real.cos (4 * Real.pi * x) / 2

/-- The kinds of the seven layers: affine, tanh, affine, Fourier, affine, tanh, affine. -/
def kinds : Array UInt64 := #[0, 1, 0, 2, 0, 1, 0]

/-- The channels before and after each layer. -/
def widths : Array UInt64 := #[1, 8, 8, 4, 4, 8, 8, 1]

/-- The largest mode of each layer: 16 for the Fourier layer. -/
def modes : Array UInt64 := #[0, 0, 0, 16, 0, 0, 0]

/-- The prediction `v`: output channel 0 of the network's exact continuum model of all seven layers,
with the words of `P` as exact reals, the period 1, and the forcing as the input. -/
noncomputable def prediction (P : Array Float) : ℝ → ℝ :=
  Library.Numerics.Fourier.Fno.netMap P kinds widths modes 1 (fun _ => forcing) 7 0

/-- The solution `u⋆(x) = (8 sin 2πx + cos 4πx − 1) / (32π²)`. -/
noncomputable def exactSolution (x : ℝ) : ℝ :=
  (8 * Real.sin (2 * Real.pi * x) + Real.cos (4 * Real.pi * x) - 1) / (32 * Real.pi ^ 2)

/-- The inputs that the checker accepts, with `m = lo.size - 1`. -/
def ValidLearned (P lo up : Array Float) (N : UInt64) : Prop :=
  P.size = 1177 ∧ (∀ j < 1177, Finite P[j]!.toBits) ∧ (∃ k ≤ 8, lo.size = 2 ^ k + 1) ∧
    up.size = lo.size ∧ (∃ k, 5 ≤ k ∧ k ≤ 11 ∧ N.toNat = 2 ^ k) ∧
    (∀ i < lo.size, Finite lo[i]!.toBits ∧ Finite up[i]!.toBits ∧ val lo i ≤ val up i) ∧
    val lo 0 ≤ 0 ∧ 0 ≤ val up 0 ∧ val lo (lo.size - 1) ≤ 0 ∧ 0 ≤ val up (lo.size - 1)

/-- Six arrays on `m` cells: `m` words in `aLo`, `aHi`, `dLo`, and `dHi` and `m + 1` in `vLo` and
`vHi`, which enclose the forcing on the cells, the prediction's second derivative inside them with
the prediction regular on each closed cell, and the prediction at the nodes. -/
def Encloses6 (P : Array Float) (m : ℕ) (aLo aHi dLo dHi vLo vHi : Array Float) : Prop :=
  aLo.size = m ∧ aHi.size = m ∧ dLo.size = m ∧ dHi.size = m ∧ vLo.size = m + 1 ∧
    vHi.size = m + 1 ∧ Enclosures aLo aHi dLo dHi vLo vHi forcing (prediction P)

/-- The master relation of `learnedPoisson`, which names no definition of this program.  The status
is 0, 1, 2, 3, or 4, and 1 exactly for invalid input.  On statuses 1, 3, and 4 the three words are
0, and on 0, 1, and 2 the node is 0.  Status 4 names the first interior node whose comparison fails
with accepted intervals, and status 3 either has node 0 or names the first interior node, whose
comparison has a rejected interval, for six arrays that enclose the forcing and the prediction.  On
status 0 or 2 the words `B`, `E`, and `R` are finite and nonnegative, `E + R / (8 m²) ≤ B`, six
such arrays satisfy the comparison inequalities and have `E` and `R` above every nodal and residual
term, and every solution `u` of `-u'' = a` on `(0, 1)` with zero boundary values lies between the
proposals at the nodes and within `B` of the prediction on `[0, 1]`.  Status 0 means `50 B ≤ 1`
and status 2 `50 B > 1`.  The clauses of statuses 0 or 2, 3, and 4 hold in one direction, and the
existential arrays of statuses 3 and 4 do not determine the node: a program that refused valid
input with status 3, or named an earlier node for arrays with a wider enclosure, would meet this
relation, and `LearnedCall` excludes both. -/
def LearnedSpec (P lo up : Array Float) (N : UInt64) (r : Report) : Prop :=
  (r.status = 0 ∨ r.status = 1 ∨ r.status = 2 ∨ r.status = 3 ∨ r.status = 4) ∧
  (r.status = 1 ↔ ¬ValidLearned P lo up N) ∧
  (r.status = 1 ∨ r.status = 3 ∨ r.status = 4 →
    r.bound = 0.0 ∧ r.nodal = 0.0 ∧ r.residual = 0.0) ∧
  (r.status = 0 ∨ r.status = 1 ∨ r.status = 2 → r.node = 0) ∧
  (r.status = 4 → ∃ aLo aHi dLo dHi vLo vHi : Array Float,
    Encloses6 P (lo.size - 1) aLo aHi dLo dHi vLo vHi ∧
    FirstFailure aLo aHi lo up r.node.toNat ∧ Accepted aLo aHi lo up r.node.toNat) ∧
  (r.status = 3 → r.node = 0 ∨ ∃ aLo aHi dLo dHi vLo vHi : Array Float,
    Encloses6 P (lo.size - 1) aLo aHi dLo dHi vLo vHi ∧
    FirstFailure aLo aHi lo up r.node.toNat ∧ ¬Accepted aLo aHi lo up r.node.toNat) ∧
  (r.status = 0 ∨ r.status = 2 →
    Finite r.bound.toBits ∧ Finite r.nodal.toBits ∧ Finite r.residual.toBits ∧
    0 ≤ value r.nodal.toBits ∧ 0 ≤ value r.residual.toBits ∧ 0 ≤ value r.bound.toBits ∧
    value r.nodal.toBits + value r.residual.toBits / (8 * ((lo.size - 1 : ℕ) : ℝ) ^ 2) ≤
      value r.bound.toBits ∧
    (∃ aLo aHi dLo dHi vLo vHi : Array Float,
      Encloses6 P (lo.size - 1) aLo aHi dLo dHi vLo vHi ∧ Comparisons aLo aHi lo up ∧
      (∀ i ≤ lo.size - 1, val vHi i - val lo i ≤ value r.nodal.toBits ∧
        val up i - val vLo i ≤ value r.nodal.toBits) ∧
      (∀ j < lo.size - 1, val dHi j + val aHi j ≤ value r.residual.toBits ∧
        -val dLo j - val aLo j ≤ value r.residual.toBits)) ∧
    ∀ u : ℝ → ℝ, Solves 1 forcing 0 0 u →
      (∀ i ≤ lo.size - 1, val lo i ≤ u ((i : ℝ) / (lo.size - 1 : ℕ)) ∧
        u ((i : ℝ) / (lo.size - 1 : ℕ)) ≤ val up i) ∧
      ∀ x ∈ Set.Icc (0 : ℝ) 1, |prediction P x - u x| ≤ value r.bound.toBits) ∧
  (r.status = 0 → 50 * value r.bound.toBits ≤ 1) ∧
  (r.status = 2 → 1 < 50 * value r.bound.toBits)

/-! ### The steps of the calculation, at the library's tables -/

/-- The coefficients of the four lifted channels. -/
def coefficients (P : Array Float) (N : UInt64) : Library.Numerics.Integration.Fourier.Coefficients :=
  Library.Numerics.Fourier.Lift.liftCoeffsWith Library.Numerics.Float64.Trig.invPi
    Library.Numerics.Float64.Trig.halfPi P N

/-- The field of the first three layers on the `2m + 1` cells of the mesh. -/
def lifted (P : Array Float) (m : UInt64) : JetVec :=
  liftedField Library.Numerics.Float64.Trig.invPi Library.Numerics.Float64.Trig.halfPi P
    (meshPoints m) (2 * m + 1)

/-- The field after the Fourier layer. -/
def fourierStep (P : Array Float) (N m : UInt64) : JetVec :=
  fourierField Library.Numerics.Float64.Trig.invPi Library.Numerics.Float64.Trig.halfPi
    (meshPoints m) P (coefficients P N).relo (coefficients P N).rehi (coefficients P N).imlo
    (coefficients P N).imhi (lifted P m).vlo (lifted P m).vhi (lifted P m).d1lo (lifted P m).d1hi
    (lifted P m).d2lo (lifted P m).d2hi (2 * m + 1)

/-- The field after the fifth layer, the affine map from 4 to 8 channels. -/
def fifthStep (P : Array Float) (N m : UInt64) : JetVec :=
  affineLayer P 1128 4 8 (fourierStep P N m).vlo (fourierStep P N m).vhi (fourierStep P N m).d1lo
    (fourierStep P N m).d1hi (fourierStep P N m).d2lo (fourierStep P N m).d2hi (2 * m + 1)

/-- The field after the sixth layer, tanh. -/
def sixthStep (P : Array Float) (N m : UInt64) : JetVec :=
  tanhLayer (fifthStep P N m).vlo (fifthStep P N m).vhi (fifthStep P N m).d1lo
    (fifthStep P N m).d1hi (fifthStep P N m).d2lo (fifthStep P N m).d2hi 8 (2 * m + 1)

/-- The output field, after the affine map from 8 channels to 1. -/
def outputStep (P : Array Float) (N m : UInt64) : JetVec :=
  affineLayer P 1168 8 1 (sixthStep P N m).vlo (sixthStep P N m).vhi (sixthStep P N m).d1lo
    (sixthStep P N m).d1hi (sixthStep P N m).d2lo (sixthStep P N m).d2hi (2 * m + 1)

/-- The forcing's jet on the closed cell `j` of `m`, the mesh's cell `2j + 1`. -/
def forcingCell (m : UInt64) (j : ℕ) : Jet2 :=
  Library.Numerics.Fourier.Lift.forcingJetWith Library.Numerics.Float64.Trig.invPi
    Library.Numerics.Float64.Trig.halfPi (meshPoints m)[2 * j + 1]! (meshPoints m)[2 * j + 2]!

/-- A step of the calculation is rejected: the coefficients, a layer's field, or the value interval
of the forcing's jet on some closed cell. -/
def Fails (P : Array Float) (N m : UInt64) : Prop :=
  (coefficients P N).status ≠ 0 ∨ (lifted P m).status ≠ 0 ∨ (fourierStep P N m).status ≠ 0 ∨
    (fifthStep P N m).status ≠ 0 ∨ (sixthStep P N m).status ≠ 0 ∨ (outputStep P N m).status ≠ 0 ∨
    ∃ j < m.toNat, (forcingCell m j).val.status ≠ 0

/-- The six arrays that the program passes to `poissonCompare`, with their status. -/
def enclosures (P : Array Float) (N m : UInt64) : Enclosed :=
  enclosuresWith Library.Numerics.Float64.Trig.invPi Library.Numerics.Float64.Trig.halfPi P N m

/-- The relation of the call theorem: `LearnedSpec`, and, with `m = lo.size - 1` as a word and
`d` the program's arrays, both directions of statuses 3, 4, and 0 or 2 in terms of `Fails` and of
the comparison checker's tests on `d` and the proposals, the report `⟨3, 0, 0, 0, 0⟩` after a failed
step, and otherwise the first failing interior node of `d` as the report's node, accepted arrays that enclose the forcing and the prediction, the report of
`poissonCompare` on them, and the comparison checker's relation `CompareSpec` of that report. -/
def LearnedCall (P lo up : Array Float) (N : UInt64) (r : Report) : Prop :=
  let m := lo.size.toUInt64 - 1
  let d := enclosures P N m
  LearnedSpec P lo up N r ∧
  (r.status = 3 ↔ ValidLearned P lo up N ∧ (Fails P N m ∨ (¬Fails P N m ∧
    ((∃ k, FirstFailure d.aLo d.aHi lo up k ∧ ¬Accepted d.aLo d.aHi lo up k) ∨
      (AllConfirmed d.aLo d.aHi lo up ∧
        ¬WordsAccepted d.aLo d.aHi d.dLo d.dHi d.vLo d.vHi lo up))))) ∧
  (r.status = 4 ↔ ValidLearned P lo up N ∧ ¬Fails P N m ∧
    ∃ k, FirstFailure d.aLo d.aHi lo up k ∧ Accepted d.aLo d.aHi lo up k) ∧
  ((r.status = 0 ∨ r.status = 2) ↔ ValidLearned P lo up N ∧ ¬Fails P N m ∧
    AllConfirmed d.aLo d.aHi lo up ∧ WordsAccepted d.aLo d.aHi d.dLo d.dHi d.vLo d.vHi lo up) ∧
  (ValidLearned P lo up N → Fails P N m → r = ⟨3, 0, 0.0, 0.0, 0.0⟩) ∧
  (ValidLearned P lo up N → ¬Fails P N m →
    ∀ k, FirstFailure d.aLo d.aHi lo up k → r.node.toNat = k) ∧
  (ValidLearned P lo up N → ¬Fails P N m →
    d.status = 0 ∧ Encloses6 P (lo.size - 1) d.aLo d.aHi d.dLo d.dHi d.vLo d.vHi ∧
    r = poissonCompare d.aLo d.aHi d.dLo d.dHi d.vLo d.vHi lo up ∧
    CompareSpec d.aLo d.aHi d.dLo d.dHi d.vLo d.vHi lo up r)

end Library.Numerics.Poisson.Learned
