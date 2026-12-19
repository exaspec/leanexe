module

public import Demos.Gate.GateProgram

@[expose] public section

/-! Six-state HCW navigation in the chief's local frame. Each endpoint is
a symmetric 7 by 7 matrix W = [P x; xᵀ b]. The last coordinate carries the
negative sum of accepted squared innovation distances. -/
namespace Demos.Navigation

open Library.Numerics.Bounds Library.Numerics.Interval
open Library.Numerics.LinearAlgebra.Symmetric
open Library.Numerics.Float64

structure Track where
  status : UInt64
  verdict : UInt64
  lower : Array Float
  upper : Array Float
  distance : Interval
  deriving Inhabited

def initial (x : Array Float) (p v : Float) : Track :=
  if x.size.toUInt64 == 6 && Gate.allFinite x 6 && finite p && finite v && 0.0 ≤ p && 0.0 ≤ v then
    let w := LeanExe.build 49 fun t =>
      let i := t / 7
      let j := t % 7
      if i == 6 && j < 6 then x[j.toNat]!
      else if j == 6 && i < 6 then x[i.toNat]!
      else if i == j && i < 6 then (if i < 3 then p else v)
      else 0.0
    ⟨0, 0, w, w, point 0.0⟩
  else ⟨1, 0, x, x, rejected⟩

/-- Row-major diag(F,1). The nonzero entries are the coefficients of
PassiveSafety.Model.flow, with sin and cos evaluated once per interval. -/
def transitionWith (inv half : Array UInt64) (rate dt : Float) : Array Interval :=
  let n := point rate
  let u := mul n (point dt)
  let s := sinI inv half u
  let c := cosI inv half u
  let one := point 1.0
  let two := point 2.0
  let three := point 3.0
  let four := point 4.0
  let six := point 6.0
  let a := sub one c
  let b := div s n
  let e := mul (div two n) a
  LeanExe.build 49 fun t =>
    if t == 0 then sub four (mul three c)
    else if t == 3 then b
    else if t == 4 then e
    else if t == 7 then mul six (sub s u)
    else if t == 8 then one
    else if t == 10 then neg e
    else if t == 11 then div (sub (mul four s) (mul three u)) n
    else if t == 16 then c
    else if t == 19 then b
    else if t == 21 then mul (mul three n) s
    else if t == 24 then c
    else if t == 25 then mul two s
    else if t == 28 then neg (mul (mul six n) a)
    else if t == 31 then neg (mul two s)
    else if t == 32 then sub (mul four c) three
    else if t == 37 then neg (mul n s)
    else if t == 40 then c
    else if t == 48 then one
    else point 0.0

def transition (rate dt : Float) : Array Interval :=
  transitionWith Trig.invPi Trig.halfPi rate dt

def at7 (a : Array Interval) (i j : UInt64) : Interval := a[(7 * i + j).toNat]!

/-- Predict the covariance and mean. The known velocity increment and
the independent velocity noise apply at the end of the interval. -/
def predict (f : Array Interval) (w kick : Array Float) (q : Float) : Array Interval :=
  let fw := LeanExe.build 49 fun t =>
    LeanExe.loop 7 (point 0.0) fun k acc =>
      add acc (mul (at7 f (t / 7) k) (point w[(7 * k + t % 7).toNat]!))
  LeanExe.build 49 fun t =>
    let i := t / 7
    let j := t % 7
    let a := LeanExe.loop 7 (point 0.0) fun k acc =>
      add acc (mul (at7 fw i k) (at7 f j k))
    if t == 48 then point w[(48 : UInt64).toNat]!
    else if i == j && 3 ≤ i then add a (point q)
    else if i == 6 && 3 ≤ j then add a (point kick[(j - 3).toNat]!)
    else if j == 6 && 3 ≤ i then add a (point kick[(i - 3).toNat]!)
    else a

/-- H selects the first three state coordinates. The sign of d is essential.
The residual in Gate is subtracted from each later row. -/
def correction (w : Array Interval) (r z : Array Float) : Elim :=
  let a := LeanExe.build 81 fun t =>
    let i := t / 9
    let j := t % 9
    let p := at7 w (if i < 3 then i else i - 3) (if j < 3 then j else j - 3)
    if i < 3 && j < 3 then add p (point r[(3 * i + j).toNat]!) else p
  let rhs := LeanExe.build 9 fun i =>
    if i < 3 then sub (at7 w i 6) (point z[i.toNat]!) else at7 w (i - 3) 6
  reduceBlock 9 3 ⟨0, a, rhs, point 0.0⟩

def posterior (w : Array Interval) (a : Elim) : Array Interval :=
  LeanExe.build 49 fun t =>
    let i := t / 7
    let j := t % 7
    if t == 48 then sub (at7 w 6 6) a.acc
    else if i == 6 then a.r[(j + 3).toNat]!
    else if j == 6 then a.r[(i + 3).toNat]!
    else a.a[((i + 3) * 9 + j + 3).toNat]!

def accepted (w : Array Interval) : Bool :=
  LeanExe.loop 49 true fun i ok => ok && w[i.toNat]!.status == 0

/-- Read one triangle so both occurrences use the same rounding error. -/
def sym (w : Array Interval) (i j : UInt64) : Interval :=
  if i < j then at7 w j i else at7 w i j

/-- Pad the diagonal by an upper bound on the absolute row sum of the
rounding errors. Each returned interval represents a single endpoint. -/
def pad (w : Array Interval) (up : Bool) : Array Interval :=
  LeanExe.build 49 fun t =>
    let i := t / 7
    let j := t % 7
    let x := mid (sym w i j)
    if i == j then
      let radius := LeanExe.loop 7 (point 0.0) fun k acc =>
        let e := sym w i k
        let d := reach e (mid e)
        if d.status == 0 then add acc (point d.value) else rejected
      let y := if up then add (point x) radius else sub (point x) radius
      if y.status == 0 then point (if up then y.hi else y.lo) else rejected
    else point x

def finish (old : Track) (l u : Array Interval) (verdict : UInt64) (d : Interval) : Track :=
  let lo := pad l false
  let hi := pad u true
  if accepted l && accepted u && accepted lo && accepted hi then
    ⟨0, verdict, LeanExe.build 49 fun t => lo[t.toNat]!.lo,
      LeanExe.build 49 fun t => hi[t.toNat]!.hi, d⟩
  else ⟨2, 0, old.lower, old.upper, rejected⟩

/-- Fail closed on a threshold crossing or a failed pivot. Only a definite
outlier or an absent observation can commit the prediction alone. -/
def observe (old : Track) (l u : Array Interval) (r z : Array Float) (g : Float) : Track :=
  let a := correction l r z
  let b := correction u r z
  if a.status == 0 && b.status == 0 then
    let x := posterior l a
    let y := posterior u b
    let d0 := sub (make old.lower[(48 : UInt64).toNat]! old.upper[(48 : UInt64).toNat]!)
      (make (at7 x 6 6).lo (at7 y 6 6).hi)
    let d := clamp d0 0.0 d0.hi
    if accepted x && accepted y && d.status == 0 && d.lo ≤ d.hi then
      if d.hi ≤ g then finish old x y 1 d
      else if g < d.lo then finish old l u 2 d
      else ⟨3, 0, old.lower, old.upper, d⟩
    else ⟨2, 0, old.lower, old.upper, rejected⟩
  else ⟨2, 0, old.lower, old.upper, rejected⟩

def noiseOK (r : Array Float) : Bool :=
  if r.size.toUInt64 == 9 && Gate.allFinite r 9 && Gate.symmetric r 3 then
    let a := LeanExe.build 9 fun t => point r[t.toNat]!
    let b := LeanExe.build 3 fun _ => point 0.0
    (reduceBlock 3 3 ⟨0, a, b, point 0.0⟩).status == 0
  else false

/-- Use only a track returned by initial or a successful advance. An empty
z means prediction only. Reuse a fixed f across observations at equal dt. -/
def advance (s : Track) (f : Array Interval) (q : Float) (kick r z : Array Float)
    (g : Float) : Track :=
  if s.status == 0 then
    if s.lower.size.toUInt64 == 49 && s.upper.size.toUInt64 == 49 &&
        f.size.toUInt64 == 49 && kick.size.toUInt64 == 3 && Gate.allFinite kick 3 &&
        finite q && 0.0 ≤ q && finite g && 0.0 ≤ g &&
        (z.size.toUInt64 == 0 || (z.size.toUInt64 == 3 && Gate.allFinite z 3 && noiseOK r)) then
      let l := predict f s.lower kick q
      let u := predict f s.upper kick q
      if accepted l && accepted u then
        if z.size.toUInt64 == 0 then finish s l u 0 (point 0.0)
        else observe s l u r z g
      else ⟨2, 0, s.lower, s.upper, rejected⟩
    else ⟨1, 0, s.lower, s.upper, rejected⟩
  else s

def navigateWith (inv half : Array UInt64) (s : Track) (rate dt q : Float) (kick r z : Array Float) (g : Float) : Track :=
  if finite rate && 0.0 < rate && finite dt && 0.0 < dt then
    advance s (transitionWith inv half rate dt) q kick r z g
  else ⟨1, 0, s.lower, s.upper, rejected⟩

def navigate (s : Track) (rate dt q : Float) (kick r z : Array Float) (g : Float) : Track :=
  navigateWith Trig.invPi Trig.halfPi s rate dt q kick r z g

/-- For an off-diagonal mean enclosure,
use half the geometric mean of the two diagonal widths as the radius. -/
def coordinate (s : Track) (i : UInt64) : Interval :=
  if s.status == 0 && i < 6 && s.lower.size.toUInt64 == 49 && s.upper.size.toUInt64 == 49 then
    let a := sub (point s.upper[(8*i).toNat]!) (point s.lower[(8*i).toNat]!)
    let b := sub (point s.upper[(48 : UInt64).toNat]!) (point s.lower[(48 : UInt64).toNat]!)
    let width := mul (clamp a 0.0 a.hi) (clamp b 0.0 b.hi)
    let root := Library.Numerics.Interval.sqrt (clamp width 0.0 width.hi)
    let total := add (point s.lower[(7*i+6).toNat]!) (point s.upper[(7*i+6).toNat]!)
    if root.status == 0 && 0.0 ≤ a.hi && 0.0 ≤ b.hi then
      mul (point 0.5) (add total (make (-root.hi) root.hi))
    else rejected
  else rejected

end Demos.Navigation
