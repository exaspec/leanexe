module

public import Library.Numerics.Interval.Program

@[expose] public section

/-!
The interval program for a linear functional of one continuous Fourier layer.  The input holds the
bounds `zlo ≤ z ≤ zhi` of the function on `[0, 1]`, the layer's parameters `b, w, r, a, c`, and the
functional's coefficients `d, p, q0, q1, q2` (`D, p, q₀, q₁, q₂` of `Spec.lean`).  `layerFunctional`
eliminates the layer before it evaluates any interval of `z`: it encloses the composed coefficients
of `compose` in `coeffP`, `coeffQ0`, `coeffQ1`, and `coeffQ2`, the half-width `(zhi - zlo)/2` of the
input in `halfWidth`, the center `D + (p + q₀)(b + (w + r)(zlo + (zhi - zlo)/2))` in
`centerWith`, and the radius `(zhi - zlo)/2 (|p'| + |q₀'| + |q₁'| + |q₂'|)` in `spread`, and
returns the sum of the center and `[-e, e]` for the upper end `e` of the radius.  The sums `p + q₀`
and `w + r` are formed before they multiply the input's offset, so an exact cancellation in either
leaves only the outward step of an exact zero.

The statuses are those of the interval library's families: 0 with the enclosure, 1 for a valid
input whose interval calculation rejected an operation, and 3 for an invalid input, a nonfinite
word or `zlo > zhi`.  A nonzero status has the ends `+0`.

`directBound` is the ordinary interval evaluation of the composition, which the module does not
export: it encloses the range of the layer from `[zlo, zhi]` and moments in `[-ρ, ρ]`, and then
applies the functional to every function in that range, with the point value and the integrals of
the layer treated independently.
-/

namespace Library.Numerics.Fourier.Functional

open Library.Numerics.Bounds Library.Numerics.Interval

/-- The twelve words of a call, in the order of the export's parameters. -/
structure Input where
  zlo : Float
  zhi : Float
  b : Float
  w : Float
  r : Float
  a : Float
  c : Float
  d : Float
  p : Float
  q0 : Float
  q1 : Float
  q2 : Float
  deriving Inhabited

/-- Every word finite and `zlo ≤ zhi`. -/
def valid (x : Input) : Bool :=
  finite x.zlo && finite x.zhi && finite x.b && finite x.w && finite x.r && finite x.a &&
    finite x.c && finite x.d && finite x.p && finite x.q0 && finite x.q1 && finite x.q2 &&
    x.zlo ≤ x.zhi

/-- `p' = p w`. -/
def coeffP (x : Input) : Interval := mul (point x.p) (point x.w)

/-- `q₀' = p r + (w + r) q₀`. -/
def coeffQ0 (x : Input) : Interval :=
  add (mul (point x.p) (point x.r)) (mul (add (point x.w) (point x.r)) (point x.q0))

/-- `q₁' = p a + w q₁ + (a q₁ + c q₂)/2`. -/
def coeffQ1 (x : Input) : Interval :=
  add (add (mul (point x.p) (point x.a)) (mul (point x.w) (point x.q1)))
    (mul (add (mul (point x.a) (point x.q1)) (mul (point x.c) (point x.q2))) (point 0.5))

/-- `q₂' = w q₂ - p c + (a q₂ - c q₁)/2`. -/
def coeffQ2 (x : Input) : Interval :=
  add (sub (mul (point x.w) (point x.q2)) (mul (point x.p) (point x.c)))
    (mul (sub (mul (point x.a) (point x.q2)) (mul (point x.c) (point x.q1))) (point 0.5))

/-- `(zhi - zlo)/2`, from the difference, which is exact for ends within a factor of two. -/
def halfWidth (x : Input) : Interval := mul (sub (point x.zhi) (point x.zlo)) (point 0.5)

/-- `D + (p + q₀)(b + (w + r)(zlo + ρ))` for an interval `rho` of the half-width `ρ`. -/
def centerWith (x : Input) (rho : Interval) : Interval :=
  add (point x.d) (mul (add (point x.p) (point x.q0))
    (add (point x.b) (mul (add (point x.w) (point x.r)) (add (point x.zlo) rho))))

/-- `|p'| + |q₀'| + |q₁'| + |q₂'|`. -/
def magnitudes (x : Input) : Interval :=
  add (add (Library.Numerics.Interval.abs (coeffP x)) (Library.Numerics.Interval.abs (coeffQ0 x)))
    (add (Library.Numerics.Interval.abs (coeffQ1 x)) (Library.Numerics.Interval.abs (coeffQ2 x)))

/-- The radius `ρ (|p'| + |q₀'| + |q₁'| + |q₂'|)`. -/
def spread (x : Input) : Interval := mul (halfWidth x) (magnitudes x)

/-- The center plus `[-e, e]` for the upper end `e` of the radius. -/
def core (x : Input) : Interval :=
  let e := spread x
  if e.status == 0 then add (centerWith x (halfWidth x)) (make (-e.hi) e.hi) else rejected

/-- The export: status 3 for an invalid input, 1 when the interval calculation rejects an
operation, and 0 with the enclosure. -/
def layerFunctional (x : Input) : Interval :=
  if valid x then
    let r := core x
    if r.status == 0 then r else ⟨1, 0, 0⟩
  else ⟨3, 0, 0⟩

/-- The ordinary interval evaluation: the range of the layer, then the functional of a function in
that range. -/
def directCore (x : Input) : Interval :=
  let rho := halfWidth x
  if rho.status == 0 then
    let z := make x.zlo x.zhi
    let osc := make (-rho.hi) rho.hi
    let f := add (add (add (point x.b) (mul (point x.w) z)) (mul (point x.r) z))
      (add (mul (point x.a) osc) (mul (point x.c) osc))
    if f.status == 0 then
      let rf := mul (sub (point f.hi) (point f.lo)) (point 0.5)
      if rf.status == 0 then
        let oscF := make (-rf.hi) rf.hi
        add (add (add (point x.d) (mul (point x.p) f)) (mul (point x.q0) f))
          (add (mul (point x.q1) oscF) (mul (point x.q2) oscF))
      else rejected
    else rejected
  else rejected

/-- The direct method with the statuses of `layerFunctional`. -/
def directBound (x : Input) : Interval :=
  if valid x then
    let r := directCore x
    if r.status == 0 then r else ⟨1, 0, 0⟩
  else ⟨3, 0, 0⟩

end Library.Numerics.Fourier.Functional
