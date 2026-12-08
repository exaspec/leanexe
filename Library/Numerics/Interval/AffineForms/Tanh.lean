module

public import Library.Numerics.Interval.AffineForms.Program
public import Library.Numerics.Interval.Relaxation.Program

@[expose] public section

/-!
Affine forms through tanh.  `formTanh` encloses the values of each form with `formRange`, takes
the parallel relaxation `α z + βᴸ ≤ tanh z ≤ α z + βᵁ` of `tanhRelax` on that interval, and
returns the forms of `α z + b` from `formAffine` with the diagonal matrix of the slopes and the
float `b` of `mid` in `[βᴸ, βᵁ]`, whose residual radii are increased by an upward bound of the
distance of `tanh z - α z` from `b`, at most half the gap `βᵁ - βᴸ` plus rounding.  Status 0 for
an accepted result, 1 when a step is rejected, and 3 for invalid forms, with empty arrays unless 0.
-/

namespace Library.Numerics.Interval.AffineForms

open Library.Numerics.Bounds Library.Numerics.Interval Library.Numerics.LinearAlgebra.Interval
open Library.Numerics.LinearAlgebra.Interval.Affine Library.Numerics.Interval.Relaxation

/-- The relaxation of `tanh` on each of the `m` intervals of `R`. -/
def relaxations (R : IntervalVec) (m : UInt64) : Array Relax :=
  LeanExe.build m fun j => tanhRelax R.lo[j.toNat]! R.hi[j.toNat]!

/-- Whether the first `m` relaxations are accepted. -/
def allRelaxed (T : Array Relax) (m : UInt64) : Bool :=
  LeanExe.loop m true fun j ok => ok && T[j.toNat]!.status == 0

/-- The diagonal matrix of the slopes, `m` rows of `m` by rows. -/
def slopes (T : Array Relax) (m : UInt64) : Array Float :=
  LeanExe.build (m * m) fun e => if e / m == e % m then T[(e / m).toNat]!.aL else 0.0

/-- A float between the two intercepts of each relaxation. -/
def intercepts (T : Array Relax) (m : UInt64) : Array Float :=
  LeanExe.build m fun j => mid T[j.toNat]!.bL T[j.toNat]!.bU

/-- The interval of `y - b[j]` for `y` between the two intercepts of relaxation `j`. -/
def gaps (T : Array Relax) (b : Array Float) (m : UInt64) : Array Interval :=
  LeanExe.build m fun j => offset T[j.toNat]!.bL T[j.toNat]!.bU b[j.toNat]!

/-- Whether the first `m` checked values are accepted. -/
def allChecked (E : Array Checked) (m : UInt64) : Bool :=
  LeanExe.loop m true fun j ok => ok && E[j.toNat]!.status == 0

/-- The forms of `α z + b` from `formAffine`, with the bound of each gap added to the residual
radius, rounded upward. -/
def formTanhWith (A : FormVec) (D : Array Interval) (m : UInt64) : FormVec :=
  if A.status == 0 then
    let E := LeanExe.build m fun j => outAdd true A.r[j.toNat]! (bound D[j.toNat]!)
    if allChecked E m then ⟨0, A.c, A.g, LeanExe.build m fun j => E[j.toNat]!.value⟩
    else ⟨1, #[], #[], #[]⟩
  else ⟨1, #[], #[], #[]⟩

/-- The forms of `tanh z` from the forms of `z` and their intervals `R`. -/
def formTanhOf (c g r h : Array Float) (m p : UInt64) (R : IntervalVec) : FormVec :=
  let T := relaxations R m
  if allRelaxed T m then
    let b := intercepts T m
    let D := gaps T b m
    if allAccepted D m then formTanhWith (formAffine (slopes T m) b c g r h m m p) D m
    else ⟨1, #[], #[], #[]⟩
  else ⟨1, #[], #[], #[]⟩

/-- The forms of `t ↦ tanh (z t)` from the `m` forms of `z` over `p` variables: `formRange`
encloses each form, `tanhRelax` relaxes `tanh` on the enclosure, and `formTanhOf` makes the forms.
Status 3 for invalid forms. -/
def formTanh (c g r h : Array Float) (m p : UInt64) : FormVec :=
  if validForms c g r h m p then
    let R := formRange c g r h m p
    if R.status == 0 then formTanhOf c g r h m p R else ⟨1, #[], #[], #[]⟩
  else ⟨3, #[], #[], #[]⟩

end Library.Numerics.Interval.AffineForms
