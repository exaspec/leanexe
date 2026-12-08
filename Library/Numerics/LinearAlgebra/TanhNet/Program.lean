module

public import Library.Numerics.LinearAlgebra.Inflated.Affine.Program
public import Library.Numerics.LinearAlgebra.Inflated.MidRad.Program
public import Library.Numerics.Interval.Jets.Program

@[expose] public section

/-!
A network of `L` layers of width `n`, each an affine map followed by tanh, on a box of inputs.
Layer `l` has the weights `Ws[l n n + i n + j]` of a square matrix stored by rows and the bias
`bs[l n + i]`.  Each export propagates the box through the layers with one of three interval affine
maps, `intervalAffine` (outward rounding), `intervalAffineInflated` (error inflation), or
`midRadMul` (midpoint-radius product, with the bias added outward), and the jet family's `tanhVal`
on each coordinate.  The result has status 0 with the ends of the output box, 1 when a layer
rejects, and 3 for invalid input, with empty arrays unless 0.
-/

namespace Library.Numerics.LinearAlgebra.TanhNet

open Library.Numerics.Bounds Library.Numerics.Interval
open Library.Numerics.LinearAlgebra.Interval.Affine (IntervalVec collect allFinite validBox
  intervalAffine)
open Library.Numerics.LinearAlgebra.Inflated.Affine (intervalAffineInflated)
open Library.Numerics.LinearAlgebra.Inflated.MidRad (midRadMul)
open Library.Numerics.Interval.Jets (tanhVal)

/-- The weights of layer `l`: `n n` words from `Ws[l n n]`. -/
def layerW (Ws : Array Float) (l n : UInt64) : Array Float :=
  LeanExe.build (n * n) fun e => Ws[(l * (n * n) + e).toNat]!

/-- The bias of layer `l`: `n` words from `bs[l n]`. -/
def layerB (bs : Array Float) (l n : UInt64) : Array Float :=
  LeanExe.build n fun i => bs[(l * n + i).toNat]!

/-- A copy of the first `n` words of `xs`: the loop's state starts from copies of the input box. -/
def copyArr (xs : Array Float) (n : UInt64) : Array Float :=
  LeanExe.build n fun i => xs[i.toNat]!

/-- `tanhVal` of each of the `n` intervals `[lo[i], hi[i]]`. -/
def tanhBox (lo hi : Array Float) (n : UInt64) : IntervalVec :=
  collect (LeanExe.build n fun i => tanhVal ⟨0, lo[i.toNat]!, hi[i.toNat]!⟩) n

/-- Layer `l` with the outward-rounded affine map `intervalAffine`. -/
def stepOutward (Ws bs : Array Float) (n l : UInt64) (s : IntervalVec) : IntervalVec :=
  let a := intervalAffine (layerW Ws l n) (layerB bs l n) s.lo s.hi n n
  if a.status == 0 then tanhBox a.lo a.hi n else ⟨1, #[], #[]⟩

/-- Layer `l` with the error-inflated affine map `intervalAffineInflated`. -/
def stepInflated (Ws bs : Array Float) (n l : UInt64) (s : IntervalVec) : IntervalVec :=
  let a := intervalAffineInflated (layerW Ws l n) (layerB bs l n) s.lo s.hi n n
  if a.status == 0 then tanhBox a.lo a.hi n else ⟨1, #[], #[]⟩

/-- Layer `l` with the midpoint-radius product `midRadMul` of the point matrix of the weights and
the column of the box, the bias added outward. -/
def stepMidRad (Ws bs : Array Float) (n l : UInt64) (s : IntervalVec) : IntervalVec :=
  let W := layerW Ws l n
  let r := midRadMul W W s.lo s.hi n n 1
  if r.status == 0 then
    let b := layerB bs l n
    collect (LeanExe.build n fun i =>
      tanhVal (add ⟨0, r.lo[i.toNat]!, r.hi[i.toNat]!⟩ (point b[i.toNat]!))) n
  else ⟨1, #[], #[]⟩

/-- Whether `n` is below `2^16`, `L` below `2^32`, `Ws` has `L n n` finite elements, `bs` has `L n`
finite elements, and `lo` and `hi` form a box of `n` finite intervals. -/
def validNet (Ws bs lo hi : Array Float) (n L : UInt64) : Bool :=
  if n < 65536 && L < 4294967296 && Ws.size.toUInt64 == L * (n * n) &&
      bs.size.toUInt64 == L * n then
    allFinite Ws && allFinite bs && validBox lo hi n
  else false

/-- The output box of the network with the outward-rounded affine map. -/
def netOutward (Ws bs lo hi : Array Float) (n L : UInt64) : IntervalVec :=
  if validNet Ws bs lo hi n L then
    LeanExe.loop L (⟨0, copyArr lo n, copyArr hi n⟩ : IntervalVec) fun l s =>
      if s.status == 0 then stepOutward Ws bs n l s else s
  else ⟨3, #[], #[]⟩

/-- The output box of the network with the error-inflated affine map. -/
def netInflated (Ws bs lo hi : Array Float) (n L : UInt64) : IntervalVec :=
  if validNet Ws bs lo hi n L then
    LeanExe.loop L (⟨0, copyArr lo n, copyArr hi n⟩ : IntervalVec) fun l s =>
      if s.status == 0 then stepInflated Ws bs n l s else s
  else ⟨3, #[], #[]⟩

/-- The output box of the network with the midpoint-radius product. -/
def netMidRad (Ws bs lo hi : Array Float) (n L : UInt64) : IntervalVec :=
  if validNet Ws bs lo hi n L then
    LeanExe.loop L (⟨0, copyArr lo n, copyArr hi n⟩ : IntervalVec) fun l s =>
      if s.status == 0 then stepMidRad Ws bs n l s else s
  else ⟨3, #[], #[]⟩

end Library.Numerics.LinearAlgebra.TanhNet
