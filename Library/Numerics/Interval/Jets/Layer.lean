module

public import Library.Numerics.Interval.Jets.Program

@[expose] public section

/-!
The tanh of a vector of jets and a jet layer.  `jetTanhVec` applies `jetTanh` to the jet of each
coordinate of a vector of jets in the box format, and `jetLayer` applies `jetAffine` and then
`jetTanhVec`, so that an affine map followed by tanh runs in one call.  A result has status 0 when
every interval is accepted, 1 when an interval operation is rejected, as after an overflow, and 3
for invalid input, with empty arrays unless 0.
-/

namespace Library.Numerics.Interval.Jets

open Library.Numerics.Bounds Library.Numerics.Interval
open Library.Numerics.LinearAlgebra.Interval.Affine

/-- The jet of coordinate `k` of a vector of jets: the three intervals at `k`, each with status 0. -/
def jetAt (vlo vhi d1lo d1hi d2lo d2hi : Array Float) (k : UInt64) : Jet2 :=
  ⟨⟨0, vlo[k.toNat]!, vhi[k.toNat]!⟩, ⟨0, d1lo[k.toNat]!, d1hi[k.toNat]!⟩,
    ⟨0, d2lo[k.toNat]!, d2hi[k.toNat]!⟩⟩

/-- Whether the three intervals of a jet are accepted. -/
def jetAccepted (J : Jet2) : Bool := J.val.status == 0 && J.d1.status == 0 && J.d2.status == 0

/-- The vector of the first `n` jets of `R`: status 0 with their ends when every jet is accepted,
and status 1 with empty arrays otherwise. -/
def collectJets (R : Array Jet2) (n : UInt64) : JetVec :=
  if LeanExe.loop n true fun k ok => ok && jetAccepted R[k.toNat]! then
    ⟨0, LeanExe.build n fun k => R[k.toNat]!.val.lo, LeanExe.build n fun k => R[k.toNat]!.val.hi,
      LeanExe.build n fun k => R[k.toNat]!.d1.lo, LeanExe.build n fun k => R[k.toNat]!.d1.hi,
      LeanExe.build n fun k => R[k.toNat]!.d2.lo, LeanExe.build n fun k => R[k.toNat]!.d2.hi⟩
  else ⟨1, #[], #[], #[], #[], #[], #[]⟩

/-- Whether the six arrays hold `n` jets: three boxes of `n` finite intervals in order. -/
def validJetVec (vlo vhi d1lo d1hi d2lo d2hi : Array Float) (n : UInt64) : Bool :=
  validBox vlo vhi n && validBox d1lo d1hi n && validBox d2lo d2hi n

/-- The jets of `t ↦ tanh (z t)` coordinate by coordinate from the jets of `z`, by `jetTanh`, or
status 3 for invalid input. -/
def jetTanhVec (vlo vhi d1lo d1hi d2lo d2hi : Array Float) (n : UInt64) : JetVec :=
  if validJetVec vlo vhi d1lo d1hi d2lo d2hi n then
    collectJets (LeanExe.build n fun k => jetTanh (jetAt vlo vhi d1lo d1hi d2lo d2hi k)) n
  else ⟨3, #[], #[], #[], #[], #[], #[]⟩

/-- The jets of `t ↦ tanh (W z(t) + b)` from the jets of the `n` coordinates of `z`: `jetAffine`
and then `jetTanhVec`.  Status 3 exactly when `jetAffine` reports invalid input, 1 when either step
rejects an interval, and 0 otherwise. -/
def jetLayer (W b vlo vhi d1lo d1hi d2lo d2hi : Array Float) (m n : UInt64) : JetVec :=
  let A := jetAffine W b vlo vhi d1lo d1hi d2lo d2hi m n
  if A.status == 0 then
    let T := jetTanhVec A.vlo A.vhi A.d1lo A.d1hi A.d2lo A.d2hi m
    if T.status == 0 then T else ⟨1, #[], #[], #[], #[], #[], #[]⟩
  else A

end Library.Numerics.Interval.Jets
