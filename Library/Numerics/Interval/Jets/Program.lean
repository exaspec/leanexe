module

public import Library.Numerics.Interval.Program
public import Library.Numerics.Interval.Elementary.Program
public import Library.Numerics.LinearAlgebra.Interval.Affine.Program

@[expose] public section

/-!
Second-order interval jets.  A `Jet2` holds intervals of a function's value and of its first and
second derivatives on a cell, and each operation computes the intervals of the result's value and
derivatives with the outward-rounded interval arithmetic of `Library.Numerics.Interval`: the sum
rule, the product rules `f'g + fg'` and `f''g + 2f'g' + fg''`, and, for a vector of jets in the
box format of `Library.Numerics.LinearAlgebra.Interval.Affine`, the affine map, whose bias has
derivative 0, and the composition with `tanh` by `y' = (1 - y²) z'` and
`y'' = (1 - y²)(z'' - 2 y z'²)`.  A component's status is 0 for an accepted interval, 1 for an
interval that the interval library rejects, as after an overflow, and 3 in every component when an
operand has an interval that is neither accepted with finite ends in order nor rejected with
status 1, or when a constant is not finite.  A rejected operand interval gives rejected result
intervals, so status 1 propagates through a chain of operations.  The relations of `Spec.lean` state
enclosures only for a jet whose three intervals have status 0, and the ends of a rejected interval
have no meaning, as in the interval library.
-/

namespace Library.Numerics.Interval.Jets

open Library.Numerics.Bounds Library.Numerics.Interval
open Library.Numerics.LinearAlgebra.Interval.Affine

/-- Intervals of a function's value and of its first and second derivatives. -/
structure Jet2 where
  val : Interval
  d1 : Interval
  d2 : Interval
  deriving Inhabited

/-- An accepted interval with finite ends in order. -/
def proper (I : Interval) : Bool := I.status == 0 && finite I.lo && finite I.hi && I.lo ≤ I.hi

/-- An interval that is `proper` or rejected with status 1, as after an overflow. -/
def wellFormed (I : Interval) : Bool := proper I || I.status == 1

/-- A jet whose three intervals are `wellFormed`. -/
def jetOk (J : Jet2) : Bool := wellFormed J.val && wellFormed J.d1 && wellFormed J.d2

/-- The result for a malformed operand: status 3 in every component. -/
def invalidJet : Jet2 := ⟨⟨3, 0.0, 0.0⟩, ⟨3, 0.0, 0.0⟩, ⟨3, 0.0, 0.0⟩⟩

/-- The jet of the constant `c`, or `invalidJet` for a nonfinite `c`. -/
def jetConst (c : Float) : Jet2 :=
  if finite c then ⟨point c, point 0.0, point 0.0⟩ else invalidJet

/-- The intervals of `f + g`. -/
def jetAddCore (A B : Jet2) : Jet2 := ⟨add A.val B.val, add A.d1 B.d1, add A.d2 B.d2⟩

/-- The jet of `f + g`, or `invalidJet` for an operand that is not `jetOk`. -/
def jetAdd (A B : Jet2) : Jet2 := if jetOk A && jetOk B then jetAddCore A B else invalidJet

/-- The intervals of `f g`: `f g`, `f' g + f g'`, and `f'' g + 2 f' g' + f g''`, with `2 f' g'` as
the sum of `f' g'` with itself. -/
def jetMulCore (A B : Jet2) : Jet2 :=
  let p := mul A.d1 B.d1
  ⟨mul A.val B.val, add (mul A.d1 B.val) (mul A.val B.d1),
    add (add (mul A.d2 B.val) (add p p)) (mul A.val B.d2)⟩

/-- The jet of `f g`, or `invalidJet` for an operand that is not `jetOk`. -/
def jetMul (A B : Jet2) : Jet2 := if jetOk A && jetOk B then jetMulCore A B else invalidJet

/-- The interval of `tanh` on `v`: the interval library's `tanhI` intersected with the range
`[-1, 1]` of `tanh`. -/
def tanhVal (v : Interval) : Interval := clamp (tanhI v) (-1.0) 1.0

/-- The interval of `1 - y²` intersected with its range `[0, 1]` for `y = tanh z`. -/
def tanhSlope (y : Interval) : Interval := clamp (sub (point 1.0) (sq y)) 0.0 1.0

/-- The jet of `tanh ∘ z` from the intervals `y` of `tanh z` and `s` of `1 - y²`: `y' = s z'` and
`y'' = s (z'' - (y + y) z'²)`. -/
def jetTanhOf (y s : Interval) (Z : Jet2) : Jet2 :=
  ⟨y, mul s Z.d1, mul s (sub Z.d2 (mul (add y y) (sq Z.d1)))⟩

/-- `jetTanhOf` with the slope interval of `y`. -/
def jetTanhWith (y : Interval) (Z : Jet2) : Jet2 := jetTanhOf y (tanhSlope y) Z

/-- The jet of `tanh ∘ z`: `y = tanh z` from `tanhVal`, `s = 1 - y²` from `tanhSlope`, `y' = s z'`,
and `y'' = s (z'' - 2 y z'²)`, each interval computed once, or `invalidJet` for an operand that is
not `jetOk`. -/
def jetTanh (Z : Jet2) : Jet2 := if jetOk Z then jetTanhWith (tanhVal Z.val) Z else invalidJet

/-- A vector of jets: a status with the ends of the boxes of the values and of the first and the
second derivatives. -/
structure JetVec where
  status : UInt64
  vlo : Array Float
  vhi : Array Float
  d1lo : Array Float
  d1hi : Array Float
  d2lo : Array Float
  d2hi : Array Float
  deriving Inhabited

/-- The jets of `W z + b` from the jets of the `n` coordinates of `z`: `intervalAffine` on the
values and `intervalMatVec` on each derivative.  Status 0 when the three are accepted, 3 when one
of them reports invalid input, and 1 otherwise. -/
def jetAffine (W b vlo vhi d1lo d1hi d2lo d2hi : Array Float) (m n : UInt64) : JetVec :=
  let v := intervalAffine W b vlo vhi m n
  let d := intervalMatVec W d1lo d1hi m n
  let e := intervalMatVec W d2lo d2hi m n
  if v.status == 0 && d.status == 0 && e.status == 0 then ⟨0, v.lo, v.hi, d.lo, d.hi, e.lo, e.hi⟩
  else if v.status == 3 || d.status == 3 || e.status == 3 then ⟨3, #[], #[], #[], #[], #[], #[]⟩
  else ⟨1, #[], #[], #[], #[], #[], #[]⟩

end Library.Numerics.Interval.Jets
