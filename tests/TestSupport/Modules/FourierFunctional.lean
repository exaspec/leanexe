module

public import Library.Numerics.Fourier.Functional.Program
public import TestSupport.Host

@[expose] public section

/-! The inputs of the verified compiler's cases of `layerFunctional`, and the case lines that native
Lean computes for them.

- `mode`: zero-average projection with a sine term, first mode removed by the layer.
- `mix`: layer sine term, point minus mean, all composed coefficients zero.
- `generic`: nonconstant input, every coefficient nonzero.
- `zeroavg`: projection with zero average and q1, q2 nonzero.
- `sineonly`: layer and projection by the sine alone.
- `constmode`: w = -r: the layer removes the mean.
- `pointmean`: z(x) minus its mean.
- `offset60`: w = -r at the offset 2^60, thin input.
- `offset60pm`: z(x) minus its mean at the offset 2^60.
- `offset40`: equal ends 2^40, coefficients without cancellation.
- `thin`: equal ends.
- `zeros`: ends +0 and -0.
- `negzeros`: ends -0 and +0.
- `subnormal`: subnormal words.
- `threshold`: every word 2^290 in magnitude, scale below 2^880.
- `negthreshold`: negative parameters 2^290.
- `overflow`: products past the largest finite value.
- `rangeoverflow`: zhi - zlo past the largest finite value.
- `reversed`: zlo > zhi.
- `reversedulp`: zlo one step above zhi.
- `large`: large values without overflow.
- `tiny`: small values.

`sweep` puts NaN, `+∞`, and `-∞` in each of the twelve positions of `generic`. -/

namespace Library.Numerics.Fourier.Functional.Cases

open TestSupport.Host

/-- The named inputs, `zlo zhi b w r a c d p q0 q1 q2`. -/
def named : List (String × Input) := [
  ("mode", ⟨(-1000.0), 1000.0, 0.0, 1.0, 0.0, (-2.0), 0.0, 0.0, 0.0, 0.0, 0.75, 0.5⟩),
  ("mix", ⟨(-1000.0), 1000.0, 3.0, 0.0, 0.5, 1.0, 1.0, 0.25, 1.0, (-1.0), (-2.0), 0.0⟩),
  ("generic", ⟨(-1.5), 2.25, 0.5, 1.25, (-0.75), 0.3, (-0.6), 0.1, 0.7, 0.2, (-0.4), 0.9⟩),
  ("zeroavg", ⟨(-2.0), 3.0, 1.0, 0.5, 0.25, (-1.5), 2.0, 0.0, 0.0, 0.0, 1.0, (-1.0)⟩),
  ("sineonly", ⟨0.0, 1.0, 0.0, 0.0, 0.0, 0.0, 1.5, 0.0, 0.0, 0.0, 0.0, 1.0⟩),
  ("constmode", ⟨0.0, 1.0, 2.0, 1.0, (-1.0), 0.5, 0.25, 0.0, 0.0, 1.0, 0.0, 0.0⟩),
  ("pointmean", ⟨0.0, 1.0, 0.0, 1.0, 0.0, 0.0, 0.0, 0.0, 1.0, (-1.0), 0.0, 0.0⟩),
  ("offset60", ⟨1.152921504606847e18, 1.1529215046068472e18, 3.0, 1.0, (-1.0), 0.5, 0.25, 0.0, 0.0, 1.0, 0.0, 0.0⟩),
  ("offset60pm", ⟨1.152921504606847e18, 1.1529215046068472e18, 0.0, 1.0, 0.0, 0.0, 0.0, 0.0, 1.0, (-1.0), 0.0, 0.0⟩),
  ("offset40", ⟨1099511627776.0, 1099511627776.0, 0.5, 1.0, 0.25, 0.5, 0.5, 1.0, 0.5, 0.5, 0.5, 0.5⟩),
  ("thin", ⟨0.3, 0.3, 1.0, 2.0, (-0.5), 0.25, 0.75, (-1.0), 0.5, 1.5, (-0.25), 0.125⟩),
  ("zeros", ⟨0.0, -0.0, 1.0, 1.0, 1.0, 1.0, 1.0, 1.0, 1.0, 1.0, 1.0, 1.0⟩),
  ("negzeros", ⟨-0.0, 0.0, 1.0, 1.0, 1.0, 1.0, 1.0, 1.0, 1.0, 1.0, 1.0, 1.0⟩),
  ("subnormal", ⟨5.0e-324, 1.0e-320, 5.0e-324, 1.0e-310, (-5.0e-324), 2.0e-315, 3.0e-320, (-1.0e-322), 5.0e-324, 1.0e-319, (-2.0e-320), 5.0e-324⟩),
  ("threshold", ⟨(-1.9892929456391466e87), 1.9892929456391466e87, 1.9892929456391466e87, 1.9892929456391466e87, 1.9892929456391466e87, 1.9892929456391466e87, 1.9892929456391466e87, 1.9892929456391466e87, 1.9892929456391466e87, 1.9892929456391466e87, 1.9892929456391466e87, 1.9892929456391466e87⟩),
  ("negthreshold", ⟨(-1.9892929456391466e87), 1.9892929456391466e87, (-1.9892929456391466e87), (-1.9892929456391466e87), (-1.9892929456391466e87), (-1.9892929456391466e87), (-1.9892929456391466e87), (-1.9892929456391466e87), (-1.9892929456391466e87), (-1.9892929456391466e87), (-1.9892929456391466e87), (-1.9892929456391466e87)⟩),
  ("overflow", ⟨(-1.0e300), 1.0e300, 1.0e300, 1.0e300, 1.0e300, 1.0e300, 1.0e300, 1.0e300, 1.0e300, 1.0e300, 1.0e300, 1.0e300⟩),
  ("rangeoverflow", ⟨(-1.7976931348623157e308), 1.7976931348623157e308, 0.0, 1.0, 0.0, 0.0, 0.0, 0.0, 1.0, 0.0, 0.0, 0.0⟩),
  ("reversed", ⟨1.0, 0.0, 1.0, 1.0, 1.0, 1.0, 1.0, 1.0, 1.0, 1.0, 1.0, 1.0⟩),
  ("reversedulp", ⟨1.0000000000000002, 1.0, 0.0, 1.0, 0.0, 0.0, 0.0, 0.0, 1.0, 0.0, 0.0, 0.0⟩),
  ("large", ⟨(-3.0e100), 5.0e100, 2.0e50, (-1.0e40), 3.0e45, 1.0e60, (-2.0e55), 1.0e120, 3.0e30, (-4.0e35), 2.0e38, (-1.0e33)⟩),
  ("tiny", ⟨(-1.0e-100), 2.0e-100, 1.0e-200, 3.0e-150, (-2.0e-160), 1.0e-170, 4.0e-180, (-1.0e-250), 2.0e-120, (-3.0e-130), 5.0e-110, 7.0e-140⟩)]

/-- `x` with the word of position `i` replaced by `v`. -/
def setAt (x : Input) (i : Nat) (v : Float) : Input :=
  match i with
  | 0 => { x with zlo := v }
  | 1 => { x with zhi := v }
  | 2 => { x with b := v }
  | 3 => { x with w := v }
  | 4 => { x with r := v }
  | 5 => { x with a := v }
  | 6 => { x with c := v }
  | 7 => { x with d := v }
  | 8 => { x with p := v }
  | 9 => { x with q0 := v }
  | 10 => { x with q1 := v }
  | _ => { x with q2 := v }

/-- NaN and both infinities in every position of `generic`. -/
def sweep : List Input :=
  let base : Input := (named.find? (·.1 == "generic")).map (·.2) |>.getD default
  (List.range 12).flatMap fun i => [nan, inf, -inf].map (setAt base i)

def args (x : Input) : List String :=
  [fl x.zlo, fl x.zhi, fl x.b, fl x.w, fl x.r, fl x.a, fl x.c, fl x.d, fl x.p, fl x.q0, fl x.q1,
    fl x.q2]

/-- The case lines of the module `fourierfunctional`.  The export allocates nothing. -/
def lines : IO Unit := do
  for x in named.map (·.2) ++ sweep do
    let r := layerFunctional x
    line "fourierfunctional" "layerFunctional" "list:i64,f64,f64" (args x)
      s!"{r.status} {r.lo.toBits} {r.hi.toBits}|0|0"

end Library.Numerics.Fourier.Functional.Cases
