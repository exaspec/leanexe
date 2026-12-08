module

public import Library.Numerics.LinearAlgebra.Interval.Affine.Program
public import Library.Numerics.Interval.Jets.Program
public import Library.Numerics.Interval.Relaxation.Program
public import Library.Numerics.Interval.Proof
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

@[expose] public section

/-!
The specification of `crownBound`.  The network is given by its layer sizes `ns[0], …, ns[L]` and the
flat arrays `W` and `b`: map `k` has the weight of row `i` and column `j` at
`W[wOff k + i ns[k] + j]` and the bias of row `i` at `b[bOff k + i]`.  `act W b ns v k` is the
vector of layer `k` on the input `v`, with vectors as functions on `ℕ` of which the first `ns[k]`
values count: layer `k + 1` is `tanh (W⁽ᵏ⁾ z⁽ᵏ⁾ + b⁽ᵏ⁾)` for `k + 1 < L` and `W⁽ᵏ⁾ z⁽ᵏ⁾ + b⁽ᵏ⁾` for the
output layer `L`; `preact` is `W⁽ᵏ⁾ z⁽ᵏ⁾ + b⁽ᵏ⁾`.  `functional` is `d₀ + p₀ᵀ` of the output.  The
relation states that an accepted result bounds the functional below and above at every input of the
box, and, equivalently, at every point `x` of a cell for every input function whose values on the
cell lie in the box, since without the integral term the output at `x` depends only on the input's
value at `x`.  On a network of one map the functional is affine in the input, with least and largest
values `affMin` and `affMax` over the box, and the relation bounds the distance of the ends from
them by `affErr`, relative to the magnitudes of the functional's terms.  For any number of maps,
`exactState` computes the backward substitution in exact arithmetic, through the lines `specLines`,
with the sign split on the exact coefficients, and `exactUpper` concretizes it over the box.  The
lines come from the forward pass `fwdAct` and `fwdPre`, interval propagation by `intervalAffine` and
`tanhVal`, and from `tanhRelax` on its preactivation intervals, or from the proposals.
`intervalAffine` and `tanhRelax` are exports of their modules with master theorems; `tanhVal`, which
the jet module compiles inside `jetTanh`, and the affine maps' helper `collect` are not exports and
have lemmas but no master theorem.  The specification names no function of `crownBound`'s program,
whose boxes and lines `actBox_eq`, `preBox_eq`, and `progLines_agree` show equal to these.
`absState` computes the magnitudes of every term that the program rounds, and `crownErr` bounds the
distance of the program's ends from the exact ones by a multiple of `absTotal`, the magnitude pass's
constant plus its coefficients times the larger magnitudes of the box ends, plus `2^-100`.
-/

namespace Library.Numerics.Interval.Crown

open CodeLib.IEEE64 (value Finite)
open Library.Numerics.Interval

/-- The size of layer `k`. -/
def dim (ns : Array UInt64) (k : ℕ) : ℕ := ns[k]!.toNat

/-- The number of maps. -/
def depth (ns : Array UInt64) : ℕ := ns.size - 1

/-- The offset of the weights of map `k`. -/
def wOff (ns : Array UInt64) : ℕ → ℕ
  | 0 => 0
  | k + 1 => wOff ns k + dim ns (k + 1) * dim ns k

/-- The offset of the biases of map `k`. -/
def bOff (ns : Array UInt64) : ℕ → ℕ
  | 0 => 0
  | k + 1 => bOff ns k + dim ns (k + 1)

/-- The value of element `i` of an array. -/
noncomputable def val (a : Array Float) (i : ℕ) : ℝ := value a[i]!.toBits

/-- The weight of row `i` and column `j` of map `k`. -/
noncomputable def wt (W : Array Float) (ns : Array UInt64) (k i j : ℕ) : ℝ :=
  val W (wOff ns k + i * dim ns k + j)

/-- The bias of row `i` of map `k`. -/
noncomputable def bs (b : Array Float) (ns : Array UInt64) (k i : ℕ) : ℝ := val b (bOff ns k + i)

/-- The vector of layer `k` of the network on the input `v`. -/
noncomputable def act (W b : Array Float) (ns : Array UInt64) (v : ℕ → ℝ) : ℕ → ℕ → ℝ
  | 0 => v
  | k + 1 => fun i =>
    let y := ∑ j ∈ Finset.range (dim ns k), wt W ns k i j * act W b ns v k j + bs b ns k i
    if k + 1 < depth ns then Real.tanh y else y

/-- The preactivation of row `i` of map `k`: `(W⁽ᵏ⁾ z⁽ᵏ⁾ + b⁽ᵏ⁾)ᵢ`. -/
noncomputable def preact (W b : Array Float) (ns : Array UInt64) (v : ℕ → ℝ) (k i : ℕ) : ℝ :=
  ∑ j ∈ Finset.range (dim ns k), wt W ns k i j * act W b ns v k j + bs b ns k i

/-- `d₀ + p₀ᵀ y⁽ᴸ⁾` on the input `v`. -/
noncomputable def functional (W b : Array Float) (ns : Array UInt64) (d0 : Float)
    (p0 : Array Float) (v : ℕ → ℝ) : ℝ :=
  value d0.toBits + ∑ i ∈ Finset.range (dim ns (depth ns)), val p0 i * act W b ns v (depth ns) i

/-- The input `v` lies in the box `[lo, hi]` of `n` coordinates. -/
def InBox (lo hi : Array Float) (n : ℕ) (v : ℕ → ℝ) : Prop :=
  ∀ j < n, val lo j ≤ v j ∧ v j ≤ val hi j

/-- Valid input: between 1 and 1023 maps, sizes below `2^16`, arrays of the sizes of the network
with finite elements, a finite constant, a box of finite ends in order, and either no proposals or
four for each neuron of the hidden layers `1, …, L - 1` with `1 ≤ K ≤ 2^16`. -/
def ValidCrown (W b : Array Float) (ns : Array UInt64) (lo hi : Array Float) (d0 : Float)
    (p0 P : Array Float) (K : UInt64) : Prop :=
  2 ≤ ns.size ∧ ns.size ≤ 1024 ∧ (∀ k < ns.size, dim ns k < 2 ^ 16) ∧
    W.size = wOff ns (depth ns) ∧ b.size = bOff ns (depth ns) ∧
    p0.size = dim ns (depth ns) ∧ lo.size = dim ns 0 ∧ hi.size = dim ns 0 ∧
    (∀ i < W.size, Finite W[i]!.toBits) ∧ (∀ i < b.size, Finite b[i]!.toBits) ∧
    (∀ i < p0.size, Finite p0[i]!.toBits) ∧ Finite d0.toBits ∧
    (∀ j < dim ns 0, Finite lo[j]!.toBits ∧ Finite hi[j]!.toBits ∧ val lo j ≤ val hi j) ∧
    (P.size = 0 ∨ (P.size = 4 * bOff ns (depth ns - 1) ∧ 1 ≤ K.toNat ∧ K.toNat ≤ 2 ^ 16))

/-- Weights, biases, functional coefficients, constant, and box ends of magnitude at most 16,
sizes at most 256, and at most 16 maps. -/
def Moderate (W b : Array Float) (ns : Array UInt64) (lo hi : Array Float) (d0 : Float)
    (p0 : Array Float) : Prop :=
  (∀ i < W.size, |val W i| ≤ 16) ∧ (∀ i < b.size, |val b i| ≤ 16) ∧
    (∀ i < p0.size, |val p0 i| ≤ 16) ∧ |value d0.toBits| ≤ 16 ∧
    (∀ j < dim ns 0, |val lo j| ≤ 16 ∧ |val hi j| ≤ 16) ∧ (∀ k < ns.size, dim ns k ≤ 256) ∧
    depth ns ≤ 16

/-- The coefficient of input `j` in `p (W⁽⁰⁾ v + b⁽⁰⁾)`. -/
noncomputable def inCoef (W : Array Float) (ns : Array UInt64) (p : ℕ → ℝ) (j : ℕ) : ℝ :=
  ∑ i ∈ Finset.range (dim ns 1), p i * wt W ns 0 i j

/-- The largest value of `d + p (W⁽⁰⁾ v + b⁽⁰⁾)` over the box `[lo, hi]`. -/
noncomputable def affMax (W b : Array Float) (ns : Array UInt64) (lo hi : Array Float) (d : ℝ)
    (p : ℕ → ℝ) : ℝ :=
  d + ∑ i ∈ Finset.range (dim ns 1), p i * bs b ns 0 i +
    ∑ j ∈ Finset.range (dim ns 0), max (inCoef W ns p j * val lo j) (inCoef W ns p j * val hi j)

/-- The least value of `d + p (W⁽⁰⁾ v + b⁽⁰⁾)` over the box `[lo, hi]`. -/
noncomputable def affMin (W b : Array Float) (ns : Array UInt64) (lo hi : Array Float) (d : ℝ)
    (p : ℕ → ℝ) : ℝ :=
  d + ∑ i ∈ Finset.range (dim ns 1), p i * bs b ns 0 i +
    ∑ j ∈ Finset.range (dim ns 0), min (inCoef W ns p j * val lo j) (inCoef W ns p j * val hi j)

/-- The allowed distance of the ends from `affMin` and `affMax`: `(ns[0] + ns[1] + 1) 2^-45` times
`|d|` plus the magnitudes of the terms of `p (W⁽⁰⁾ v + b⁽⁰⁾)` on the box, plus `2^-1000`. -/
noncomputable def affErr (W b : Array Float) (ns : Array UInt64) (lo hi : Array Float) (d : ℝ)
    (p : ℕ → ℝ) : ℝ :=
  (dim ns 0 + dim ns 1 + 1) * (|d| + ∑ i ∈ Finset.range (dim ns 1), |p i| *
    (|bs b ns 0 i| + ∑ j ∈ Finset.range (dim ns 0), |wt W ns 0 i j| * max |val lo j| |val hi j|)) /
    2 ^ 45 + 1 / 2 ^ 1000

/-- Relaxations by map `k` and neuron `i` of layer `k + 1`: the slopes and intercepts of the lower
and upper lines, and a bound `M k i` of the neuron's preactivation. -/
structure Lines where
  aL : ℕ → ℕ → ℝ
  bL : ℕ → ℕ → ℝ
  aU : ℕ → ℕ → ℝ
  bU : ℕ → ℕ → ℝ
  M : ℕ → ℕ → ℝ

/-- The weights of map `k`, `ns[k+1]` rows of `ns[k]`, from `W`. -/
def mapW (W : Array Float) (ns : Array UInt64) (k : ℕ) : Array Float :=
  W.extract (wOff ns k) (wOff ns (k + 1))

/-- The biases of map `k`, from `b`. -/
def mapB (b : Array Float) (ns : Array UInt64) (k : ℕ) : Array Float :=
  b.extract (bOff ns k) (bOff ns (k + 1))

/-- The jet family's `tanhVal` of each of the `n` intervals of an accepted box, collected by
`collect` of the interval affine maps, and a rejection otherwise. -/
def tanhVec (Y : LinearAlgebra.Interval.Affine.IntervalVec) (n : UInt64) :
    LinearAlgebra.Interval.Affine.IntervalVec :=
  if Y.status == 0 then
    LinearAlgebra.Interval.Affine.collect
      (LeanExe.build n fun i => Jets.tanhVal ⟨0, Y.lo[i.toNat]!, Y.hi[i.toNat]!⟩) n
  else ⟨1, #[], #[]⟩

/-- The interval box of layer `k` by interval propagation: the input box for `k = 0`, and otherwise
`tanhVec` of `intervalAffine` of map `k - 1` on the box of layer `k - 1`, while the boxes are
accepted. -/
def fwdAct (W b : Array Float) (ns : Array UInt64) (lo hi : Array Float) :
    ℕ → LinearAlgebra.Interval.Affine.IntervalVec
  | 0 => ⟨0, lo, hi⟩
  | k + 1 =>
    if (fwdAct W b ns lo hi k).status == 0 then
      tanhVec (LinearAlgebra.Interval.Affine.intervalAffine (mapW W ns k) (mapB b ns k)
        (fwdAct W b ns lo hi k).lo (fwdAct W b ns lo hi k).hi ns[k + 1]! ns[k]!) ns[k + 1]!
    else fwdAct W b ns lo hi k

/-- The interval box of the preactivations of map `k`: `intervalAffine` of map `k` on the box of
layer `k`. -/
def fwdPre (W b : Array Float) (ns : Array UInt64) (lo hi : Array Float) (k : ℕ) :
    LinearAlgebra.Interval.Affine.IntervalVec :=
  if (fwdAct W b ns lo hi k).status == 0 then
    LinearAlgebra.Interval.Affine.intervalAffine (mapW W ns k) (mapB b ns k)
      (fwdAct W b ns lo hi k).lo (fwdAct W b ns lo hi k).hi ns[k + 1]! ns[k]!
  else ⟨1, #[], #[]⟩

/-- The lines of the forward pass: `tanhRelax` on each preactivation interval of `fwdPre`
without proposals, and the proposals `P[4 (bOff k + i) + 0..3]` otherwise, with the larger
magnitude of the ends of each preactivation interval. -/
noncomputable def specLines (W b : Array Float) (ns : Array UInt64) (lo hi P : Array Float) :
    Lines where
  aL k i := if P.size = 0 then value (Relaxation.tanhRelax (fwdPre W b ns lo hi k).lo[i]!
      (fwdPre W b ns lo hi k).hi[i]!).aL.toBits else val P (4 * (bOff ns k + i))
  bL k i := if P.size = 0 then value (Relaxation.tanhRelax (fwdPre W b ns lo hi k).lo[i]!
      (fwdPre W b ns lo hi k).hi[i]!).bL.toBits else val P (4 * (bOff ns k + i) + 1)
  aU k i := if P.size = 0 then value (Relaxation.tanhRelax (fwdPre W b ns lo hi k).lo[i]!
      (fwdPre W b ns lo hi k).hi[i]!).aU.toBits else val P (4 * (bOff ns k + i) + 2)
  bU k i := if P.size = 0 then value (Relaxation.tanhRelax (fwdPre W b ns lo hi k).lo[i]!
      (fwdPre W b ns lo hi k).hi[i]!).bU.toBits else val P (4 * (bOff ns k + i) + 3)
  M k i := max |val (fwdPre W b ns lo hi k).lo i| |val (fwdPre W b ns lo hi k).hi i|

/-- The exact step of a functional `(d, p)` through the tanh after map `k`: the upper line where the
coefficient is at least 0 and the lower line otherwise (Hsiang, George, and Anandkumar,
arXiv:2611.09038v1, Appendix D.3). -/
noncomputable def exactTanh (ns : Array UInt64) (Ln : Lines) (k : ℕ) (s : ℝ × (ℕ → ℝ)) :
    ℝ × (ℕ → ℝ) :=
  (s.1 + ∑ i ∈ Finset.range (dim ns (k + 1)),
      s.2 i * (if 0 ≤ s.2 i then Ln.bU k i else Ln.bL k i),
    fun i => s.2 i * (if 0 ≤ s.2 i then Ln.aU k i else Ln.aL k i))

/-- The exact step of a functional `(d, p)` through map `k`: `d + pᵀ b` and `Wᵀ p` (Hsiang, George,
and Anandkumar, arXiv:2611.09038v1, Appendix D.2). -/
noncomputable def exactAffine (W b : Array Float) (ns : Array UInt64) (k : ℕ) (s : ℝ × (ℕ → ℝ)) :
    ℝ × (ℕ → ℝ) :=
  (s.1 + ∑ i ∈ Finset.range (dim ns (k + 1)), s.2 i * bs b ns k i,
    fun j => ∑ i ∈ Finset.range (dim ns (k + 1)), s.2 i * wt W ns k i j)

/-- The exact backward substitution of `d + pᵀ y⁽ᴸ⁾` after `r` steps, in the order of
`crownBound`: step `r` applies `exactTanh` for the tanh after map `L - 1 - r` when `r > 0`, then
`exactAffine` for that map. -/
noncomputable def exactState (W b : Array Float) (ns : Array UInt64) (Ln : Lines) (d : ℝ)
    (p : ℕ → ℝ) : ℕ → ℝ × (ℕ → ℝ)
  | 0 => (d, p)
  | r + 1 => exactAffine W b ns (depth ns - 1 - r)
      (if r = 0 then exactState W b ns Ln d p r
        else exactTanh ns Ln (depth ns - 1 - r) (exactState W b ns Ln d p r))

/-- The exact backward substitution followed by the exact concretization over the box `[lo, hi]`
(Hsiang, George, and Anandkumar, arXiv:2611.09038v1, Appendix D.5): an upper bound of `d + pᵀ y⁽ᴸ⁾`
over the box when the lines relax tanh on boxes that hold the preactivations. -/
noncomputable def exactUpper (W b : Array Float) (ns : Array UInt64) (lo hi : Array Float)
    (Ln : Lines) (d : ℝ) (p : ℕ → ℝ) : ℝ :=
  (exactState W b ns Ln d p (depth ns)).1 + ∑ j ∈ Finset.range (dim ns 0),
    max ((exactState W b ns Ln d p (depth ns)).2 j * val lo j)
      ((exactState W b ns Ln d p (depth ns)).2 j * val hi j)

/-- The exact lower bound: the negated exact upper bound of `-d - pᵀ y⁽ᴸ⁾`. -/
noncomputable def exactLower (W b : Array Float) (ns : Array UInt64) (lo hi : Array Float)
    (Ln : Lines) (d : ℝ) (p : ℕ → ℝ) : ℝ :=
  -exactUpper W b ns lo hi Ln (-d) (fun i => -p i)

/-- The magnitude bound of the values of layer `k` that multiplies the rounding distances of the
coefficients in the step through map `k`: the larger magnitude of the box ends for the input
layer, and 1, the range of tanh, otherwise. -/
noncomputable def inMag (lo hi : Array Float) (k j : ℕ) : ℝ :=
  if k = 0 then max |val lo j| |val hi j| else 1

/-- The step of the magnitudes through the tanh after map `k`: each coefficient magnitude times
the larger slope magnitude `max(|aL|, |aU|)`, and the constant magnitude increased by the
coefficients' magnitudes times the larger intercept magnitude and the new coefficients' magnitudes
times the preactivation bounds; the larger magnitudes cover the line that the program selects by
the sign of its rounded coefficient as well as the exact selection. -/
noncomputable def absTanh (ns : Array UInt64) (Ln : Lines) (k : ℕ) (s : ℝ × (ℕ → ℝ)) :
    ℝ × (ℕ → ℝ) :=
  (s.1 + ∑ i ∈ Finset.range (dim ns (k + 1)),
      (s.2 i * max |Ln.bL k i| |Ln.bU k i| + s.2 i * max |Ln.aL k i| |Ln.aU k i| * Ln.M k i),
    fun i => s.2 i * max |Ln.aL k i| |Ln.aU k i|)

/-- The step of the magnitudes through map `k`: `|W|ᵀ μ`, and the constant magnitude increased by
`μᵀ |b|` and the new coefficients' magnitudes times `inMag`. -/
noncomputable def absAffine (W b : Array Float) (ns : Array UInt64) (lo hi : Array Float) (k : ℕ)
    (s : ℝ × (ℕ → ℝ)) : ℝ × (ℕ → ℝ) :=
  (s.1 + ∑ i ∈ Finset.range (dim ns (k + 1)), s.2 i * |bs b ns k i| +
      ∑ j ∈ Finset.range (dim ns k),
        (∑ i ∈ Finset.range (dim ns (k + 1)), s.2 i * |wt W ns k i j|) * inMag lo hi k j,
    fun j => ∑ i ∈ Finset.range (dim ns (k + 1)), s.2 i * |wt W ns k i j|)

/-- The magnitudes after `r` steps, from `|d|` and `|p|`, in the order of `exactState`. -/
noncomputable def absState (W b : Array Float) (ns : Array UInt64) (lo hi : Array Float)
    (Ln : Lines) (d : ℝ) (p : ℕ → ℝ) : ℕ → ℝ × (ℕ → ℝ)
  | 0 => (|d|, fun i => |p i|)
  | r + 1 => absAffine W b ns lo hi (depth ns - 1 - r)
      (if r = 0 then absState W b ns lo hi Ln d p r
        else absTanh ns Ln (depth ns - 1 - r) (absState W b ns lo hi Ln d p r))

/-- The number of neurons of all layers. -/
def neurons (ns : Array UInt64) : ℕ := ∑ k ∈ Finset.range ns.size, dim ns k

/-- The total magnitude of the terms that the program rounds: the magnitude pass's constant plus
its coefficients times the larger magnitudes of the box ends. -/
noncomputable def absTotal (W b : Array Float) (ns : Array UInt64) (lo hi : Array Float)
    (Ln : Lines) (d : ℝ) (p : ℕ → ℝ) : ℝ :=
  (absState W b ns lo hi Ln d p (depth ns)).1 + ∑ j ∈ Finset.range (dim ns 0),
    (absState W b ns lo hi Ln d p (depth ns)).2 j * max |val lo j| |val hi j|

/-- The allowed distance of `crownBound`'s ends from the exact backward substitution and
concretization: `(L + 1)(7N + 6) 2^-48` times `absTotal`, with `N` the number of neurons, plus
`2^-100`. -/
noncomputable def crownErr (W b : Array Float) (ns : Array UInt64) (lo hi : Array Float)
    (Ln : Lines) (d : ℝ) (p : ℕ → ℝ) : ℝ :=
  (depth ns + 1) * (7 * neurons ns + 6) * absTotal W b ns lo hi Ln d p / 2 ^ 48 + 1 / 2 ^ 100

/-- What `crownBound` returns: status 0, 1, 2, or 3, with 3 exactly for invalid input and 2 only
when proposals are given.  An accepted result has finite ends that bound `d₀ + p₀ᵀ y⁽ᴸ⁾` below and
above at every input of the box, and so at every point of a cell for every input function whose
values on the cell lie in the box; with proposals, every proposed relaxation, read at
`P[4 (bOff k + i) + 0..3]` for neuron `i` of map `k`, holds at that neuron's preactivation for
every input of the box.  Moderate valid input gives status 0 without proposals, and status 0 or 2
with proposals of magnitude at most 16; for a network of one map, an affine map without tanh, it
gives status 0 with ends within `affErr` of the least and largest values of the functional over the
box.  On such input with proposals of magnitude at most 16, an accepted result has each end within
`crownErr` of `exactUpper` and `exactLower`, the same backward substitution and concretization in
exact arithmetic with the lines `specLines` of the forward pass of interval propagation; this
distance bounds what the rounding of the coefficients and of the concretization adds, and bounds
no distance from the range of the functional over the box. -/
def CrownSpec (W b : Array Float) (ns : Array UInt64) (lo hi : Array Float) (d0 : Float)
    (p0 P : Array Float) (K : UInt64) (r : Interval) : Prop :=
  (r.status = 0 ∨ r.status = 1 ∨ r.status = 2 ∨ r.status = 3) ∧
    (r.status = 3 ↔ ¬ValidCrown W b ns lo hi d0 p0 P K) ∧
    (r.status = 2 → P.size ≠ 0) ∧
    (r.status = 0 → ValidCrown W b ns lo hi d0 p0 P K ∧ Finite r.lo.toBits ∧ Finite r.hi.toBits ∧
      (∀ v, InBox lo hi (dim ns 0) v →
        value r.lo.toBits ≤ functional W b ns d0 p0 v ∧
          functional W b ns d0 p0 v ≤ value r.hi.toBits) ∧
      (∀ (a : ℝ → ℕ → ℝ) (c₀ c₁ : ℝ), (∀ s ∈ Set.Icc c₀ c₁, InBox lo hi (dim ns 0) (a s)) →
        ∀ x ∈ Set.Icc c₀ c₁, value r.lo.toBits ≤ functional W b ns d0 p0 (a x) ∧
          functional W b ns d0 p0 (a x) ≤ value r.hi.toBits) ∧
      (P.size ≠ 0 → ∀ k, k + 1 < depth ns → ∀ i < dim ns (k + 1), ∀ v,
        InBox lo hi (dim ns 0) v →
        val P (4 * (bOff ns k + i)) * preact W b ns v k i + val P (4 * (bOff ns k + i) + 1) ≤
            Real.tanh (preact W b ns v k i) ∧
          Real.tanh (preact W b ns v k i) ≤
            val P (4 * (bOff ns k + i) + 2) * preact W b ns v k i +
              val P (4 * (bOff ns k + i) + 3))) ∧
    (ValidCrown W b ns lo hi d0 p0 P K → Moderate W b ns lo hi d0 p0 →
      (P.size = 0 → r.status = 0) ∧
      ((∀ i < P.size, |val P i| ≤ 16) → r.status = 0 ∨ r.status = 2) ∧
      (depth ns = 1 → r.status = 0 ∧
        affMin W b ns lo hi (value d0.toBits) (val p0) -
            affErr W b ns lo hi (value d0.toBits) (val p0) ≤ value r.lo.toBits ∧
          value r.hi.toBits ≤ affMax W b ns lo hi (value d0.toBits) (val p0) +
            affErr W b ns lo hi (value d0.toBits) (val p0)) ∧
      ((∀ i < P.size, |val P i| ≤ 16) → r.status = 0 →
        |value r.hi.toBits -
            exactUpper W b ns lo hi (specLines W b ns lo hi P) (value d0.toBits) (val p0)| ≤
          crownErr W b ns lo hi (specLines W b ns lo hi P) (value d0.toBits) (val p0) ∧
        |value r.lo.toBits -
            exactLower W b ns lo hi (specLines W b ns lo hi P) (value d0.toBits) (val p0)| ≤
          crownErr W b ns lo hi (specLines W b ns lo hi P) (value d0.toBits) (val p0)))

end Library.Numerics.Interval.Crown
