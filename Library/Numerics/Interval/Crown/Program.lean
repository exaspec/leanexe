module

public import Library.Numerics.Interval.AffineForms.Program
public import Library.Numerics.Interval.Relaxation.Program
public import Library.Numerics.LinearAlgebra.Interval.Program

@[expose] public section

/-!
A backward-substitution (CROWN) bound for a network of pointwise affine maps and tanh, following
Appendix D of Hsiang, George, and Anandkumar (arXiv:2611.09038v1) without the integral term.  The
network has `L` affine maps `y⁽ᵏ⁺¹⁾ = W⁽ᵏ⁾ z⁽ᵏ⁾ + b⁽ᵏ⁾`, `z⁽ᵏ⁺¹⁾ = tanh y⁽ᵏ⁺¹⁾` between them, input
`z⁽⁰⁾` in the box `[lo, hi]`, and output `y⁽ᴸ⁾`; the layer sizes are `ns[0], …, ns[L]`, and the
weights and biases of all maps are stored one after the other in `W` and `b`.  The backward pass
replaces an upper functional `d + pᵀ z⁽ᵏ⁾` of a layer by one of the layer before a tanh with a
relaxation of each neuron on its preactivation interval, the upper line where the coefficient is
at least 0 and the lower line otherwise (Appendix D.3), and by one of the layer before an affine
map with `p ← Wᵀ p` and `d ← d + pᵀ b` (Appendix D.2); at the input, the interval dot product over
the box bounds `pᵀ z⁽⁰⁾` (Appendix D.5).  Each step encloses the new coefficients with outward
rounding, keeps a float of each interval with `mid`, and adds the bound of its distance from every
point of the interval, times a bound of the layer's values, to `d` with upward rounding.  The
preactivation intervals come from interval propagation through the maps and the jet family's
`tanhVal`, and each relaxation is `tanhRelax` or a proposed one that `tanhCheck` certifies on a
uniform partition of the interval.  The lower bound is the negated upper bound of
`-d₀ - p₀ᵀ y⁽ᴸ⁾`.
-/

namespace Library.Numerics.Interval.Crown

open Library.Numerics.Bounds Library.Numerics.Interval Library.Numerics.Interval.Jets
open Library.Numerics.LinearAlgebra.Interval Library.Numerics.LinearAlgebra.Interval.Affine
open Library.Numerics.Interval.AffineForms Library.Numerics.Interval.Relaxation

/-- The offset of the weights of map `k` in `W`: `Σ_{j<k} ns[j+1] ns[j]`. -/
def wOffAt (ns : Array UInt64) (k : UInt64) : UInt64 :=
  LeanExe.loop k 0 fun j acc => acc + ns[(j + 1).toNat]! * ns[j.toNat]!

/-- The offset of the biases of map `k` in `b`: `Σ_{j<k} ns[j+1]`. -/
def bOffAt (ns : Array UInt64) (k : UInt64) : UInt64 :=
  LeanExe.loop k 0 fun j acc => acc + ns[(j + 1).toNat]!

/-- The weights of map `k`, `ns[k+1]` rows of `ns[k]`. -/
def weights (W : Array Float) (ns : Array UInt64) (k : UInt64) : Array Float :=
  LeanExe.build (ns[(k + 1).toNat]! * ns[k.toNat]!) fun e => W[(wOffAt ns k + e).toNat]!

/-- The transposed weights of map `k`, `ns[k]` rows of `ns[k+1]`. -/
def weightsT (W : Array Float) (ns : Array UInt64) (k : UInt64) : Array Float :=
  LeanExe.build (ns[k.toNat]! * ns[(k + 1).toNat]!) fun e =>
    W[(wOffAt ns k + e % ns[(k + 1).toNat]! * ns[k.toNat]! + e / ns[(k + 1).toNat]!).toNat]!

/-- The biases of map `k`. -/
def biases (b : Array Float) (ns : Array UInt64) (k : UInt64) : Array Float :=
  LeanExe.build ns[(k + 1).toNat]! fun i => b[(bOffAt ns k + i).toNat]!

/-- `tanhVal` of each of the `n` intervals of an accepted box. -/
def tanhBox (Y : IntervalVec) (n : UInt64) : IntervalVec :=
  if Y.status == 0 then
    collect (LeanExe.build n fun i => tanhVal ⟨0, Y.lo[i.toNat]!, Y.hi[i.toNat]!⟩) n
  else ⟨1, #[], #[]⟩

/-- The box of the values of layer `k` for `k < L`: the input box for `k = 0`, and otherwise `tanh`
of the box of the preceding map, by interval propagation. -/
def actBox (W b : Array Float) (ns : Array UInt64) (lo hi : Array Float) (k : UInt64) :
    IntervalVec :=
  LeanExe.loop k (⟨0, lo, hi⟩ : IntervalVec) fun j B =>
    if B.status == 0 then
      tanhBox (intervalAffine (weights W ns j) (biases b ns j) B.lo B.hi ns[(j + 1).toNat]!
        ns[j.toNat]!) ns[(j + 1).toNat]!
    else B

/-- The box of the preactivations of map `k`. -/
def preBox (W b : Array Float) (ns : Array UInt64) (lo hi : Array Float) (k : UInt64) :
    IntervalVec :=
  let B := actBox W b ns lo hi k
  if B.status == 0 then
    intervalAffine (weights W ns k) (biases b ns k) B.lo B.hi ns[(k + 1).toNat]! ns[k.toNat]!
  else ⟨1, #[], #[]⟩

/-- The nodes of the partition of `[l, u]` into `K` cells of nearly equal width, with the ends
`l` and `u` exact. -/
def nodes (l u : Float) (K : UInt64) : Array Float :=
  LeanExe.build (K + 1) fun j =>
    if j == 0 then l else if j == K then u else l + (u - l) * (j.toFloat / K.toFloat)

/-- A proposed relaxation of `tanh` on `[l, u]`, accepted with status 0 when `tanhCheck` certifies
it on `nodes l u K`, and status 2 otherwise. -/
def propose (aL bL aU bU l u : Float) (K : UInt64) : Relax :=
  if tanhCheck (nodes l u K) aL bL aU bU == 0 then ⟨0, aL, bL, aU, bU⟩
  else ⟨2, 0.0, 0.0, 0.0, 0.0⟩

/-- The relaxations of the neurons of map `k` on its preactivation box: `tanhRelax` when no
proposals are given, and the proposals `P[4 (bOff k + i) + 0..3]` checked by `propose` otherwise. -/
def relaxAt (W b : Array Float) (ns : Array UInt64) (lo hi P : Array Float) (K : UInt64)
    (k : UInt64) : Array Relax :=
  let Y := preBox W b ns lo hi k
  let m := ns[(k + 1).toNat]!
  if Y.status == 0 then
    if P.size.toUInt64 == 0 then LeanExe.build m fun i => tanhRelax Y.lo[i.toNat]! Y.hi[i.toNat]!
    else
      LeanExe.build m fun i =>
        let o := 4 * (bOffAt ns k + i)
        propose P[o.toNat]! P[(o + 1).toNat]! P[(o + 2).toNat]! P[(o + 3).toNat]!
          Y.lo[i.toNat]! Y.hi[i.toNat]! K
  else LeanExe.build m fun _ => (⟨1, 0.0, 0.0, 0.0, 0.0⟩ : Relax)

/-- 0 when every relaxation is accepted, 2 when a proposal was not certified, and 1 otherwise. -/
def relaxStatus (R : Array Relax) (m : UInt64) : UInt64 :=
  LeanExe.loop m 0 fun i s =>
    let t := R[i.toNat]!.status
    if t == 0 then s else if t == 2 || s == 2 then 2 else 1

/-- An upper functional `d + pᵀ z` with a status. -/
structure Back where
  status : UInt64
  d : Float
  p : Array Float
  deriving Inhabited

/-- The step that replaces exact coefficients `q` in the box `Q` and an exact constant `c` in `B`
by floats: `p' = mid Q`, and `d' = d + B.hi + Σⱼ eⱼ Mⱼ` rounded upward, where `eⱼ` bounds the
distance of `p'ⱼ` from every point of `Qⱼ` and `Mⱼ` bounds the magnitude of the layer's value. -/
def advance (d : Float) (Q : IntervalVec) (B : Interval) (M : Array Float) (n : UInt64) : Back :=
  if Q.status == 0 && B.status == 0 then
    let p' := mids Q n
    let D := offsets Q p' n
    if allAccepted D n then
      let e := LeanExe.build n fun j => bound D[j.toNat]!
      let C := intervalDot e M M
      let s := outAdd true d B.hi
      if C.status == 0 && s.status == 0 then
        let t := outAdd true s.value C.hi
        if t.status == 0 then ⟨0, t.value, p'⟩ else ⟨1, 0.0, #[]⟩
      else ⟨1, 0.0, #[]⟩
    else ⟨1, 0.0, #[]⟩
  else ⟨1, 0.0, #[]⟩

/-- The magnitude bounds `max (-lo, hi)` of the `n` intervals of a box. -/
def mags (lo hi : Array Float) (n : UInt64) : Array Float :=
  LeanExe.build n fun j => bound ⟨0, lo[j.toNat]!, hi[j.toNat]!⟩

/-- The functional through map `k`: `p ← Wᵀ p`, `d ← d + pᵀ b`, with the values of layer `k`
bounded by the input box for `k = 0` and by 1, the range of `tanh`, otherwise. -/
def backAffine (W b : Array Float) (ns : Array UInt64) (lo hi : Array Float) (k : UInt64)
    (S : Back) : Back :=
  let m := ns[(k + 1).toNat]!
  let n := ns[k.toNat]!
  let bk := biases b ns k
  advance S.d (intervalMatVec (weightsT W ns k) S.p S.p n m) (intervalDot S.p bk bk)
    (if k == 0 then mags lo hi n else LeanExe.build n fun _ => 1.0) n

/-- The functional through `tanh` on the `m` neurons with relaxations `R` on the box `Y`: the upper
line where the coefficient is at least 0 and the lower line otherwise. -/
def backTanh (R : Array Relax) (Y : IntervalVec) (m : UInt64) (S : Back) : Back :=
  let a := LeanExe.build m fun i => if 0.0 ≤ S.p[i.toNat]! then R[i.toNat]!.aU else R[i.toNat]!.aL
  let c := LeanExe.build m fun i => if 0.0 ≤ S.p[i.toNat]! then R[i.toNat]!.bU else R[i.toNat]!.bL
  advance S.d (collect (LeanExe.build m fun i => dotTerm S.p[i.toNat]! a[i.toNat]! a[i.toNat]!) m)
    (intervalDot S.p c c) (mags Y.lo Y.hi m) m

/-- Backward step `r` of `L`, through map `k = L - 1 - r` and, for `r > 0`, the tanh after it. -/
def backStep (W b : Array Float) (ns : Array UInt64) (lo hi P : Array Float) (K L : UInt64)
    (r : UInt64) (S : Back) : Back :=
  if S.status == 0 then
    let k := L - 1 - r
    if r == 0 then backAffine W b ns lo hi k S
    else
      let R := relaxAt W b ns lo hi P K k
      let st := relaxStatus R ns[(k + 1).toNat]!
      if st == 0 then
        let S1 := backTanh R (preBox W b ns lo hi k) ns[(k + 1).toNat]! S
        if S1.status == 0 then backAffine W b ns lo hi k S1 else S1
      else ⟨st, 0.0, #[]⟩
  else S

/-- An upper bound of `d + pᵀ y⁽ᴸ⁾` over the box: the backward pass and the concretization. -/
def upper (W b : Array Float) (ns : Array UInt64) (lo hi P : Array Float) (K : UInt64) (d : Float)
    (p : Array Float) : Checked :=
  let L := ns.size.toUInt64 - 1
  let S := LeanExe.loop L (⟨0, d, p⟩ : Back) (backStep W b ns lo hi P K L)
  if S.status == 0 then
    let C := intervalDot S.p lo hi
    let t := outAdd true S.d C.hi
    if C.status == 0 && t.status == 0 then ⟨0, t.value⟩ else ⟨1, 0.0⟩
  else ⟨S.status, 0.0⟩

/-- Whether each of the sizes is below `2^16`. -/
def smallDims (ns : Array UInt64) : Bool :=
  LeanExe.loop ns.size.toUInt64 true fun j ok => ok && ns[j.toNat]! < 65536

/-- Valid input: between 1 and 1023 maps, sizes below `2^16`, arrays of the sizes of the network,
finite weights, biases, coefficients, and constant, a box of finite ends in order, and either no
proposals or four for each neuron of a hidden layer with `1 ≤ K ≤ 2^16`. -/
def validCrown (W b : Array Float) (ns : Array UInt64) (lo hi : Array Float) (d0 : Float)
    (p0 P : Array Float) (K : UInt64) : Bool :=
  let L := ns.size.toUInt64 - 1
  if 2 ≤ ns.size.toUInt64 && ns.size.toUInt64 ≤ 1024 && smallDims ns then
    W.size.toUInt64 == wOffAt ns L && b.size.toUInt64 == bOffAt ns L &&
      p0.size.toUInt64 == ns[L.toNat]! && allFinite W && allFinite b && allFinite p0 &&
      finite d0 && validBox lo hi ns[(0 : UInt64).toNat]! &&
      (P.size.toUInt64 == 0 ||
        (P.size.toUInt64 == 4 * bOffAt ns (L - 1) && 1 ≤ K && K ≤ 65536))
  else false

/-- The negation of each element. -/
def negs (p : Array Float) : Array Float := LeanExe.build p.size.toUInt64 fun i => -p[i.toNat]!

/-- **The CROWN bound** of `d₀ + p₀ᵀ y⁽ᴸ⁾` over the input box: status 0 with the lower and upper
bound, 1 when an interval operation is rejected, 2 when a proposed relaxation is not certified, and
3 for invalid input. -/
def crownBound (W b : Array Float) (ns : Array UInt64) (lo hi : Array Float) (d0 : Float)
    (p0 P : Array Float) (K : UInt64) : Interval :=
  if validCrown W b ns lo hi d0 p0 P K then
    let U := upper W b ns lo hi P K d0 p0
    let V := upper W b ns lo hi P K (-d0) (negs p0)
    if U.status == 0 && V.status == 0 then ⟨0, -V.value, U.value⟩
    else if U.status == 2 || V.status == 2 then ⟨2, 0.0, 0.0⟩ else ⟨1, 0.0, 0.0⟩
  else ⟨3, 0.0, 0.0⟩

end Library.Numerics.Interval.Crown
