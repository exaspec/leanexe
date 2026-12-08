module

public import Demos.LineRatingForecast.Program
public import TestSupport.Modules.Trajectory

@[expose] public section

/-! The inputs of the verified compiler's cases of the line rating forecast's gate, and the case
lines that native Lean computes for them.  The field is the quartic heat balance of a Drake
conductor in cK and s of `tests/lineratingforecast/check.py`, whose words that script compares with
its model, and the candidates come from the Taylor integrator of the trajectory checker's cases. -/

namespace Demos.LineRatingForecast.Cases

open TestSupport.Host Library.Numerics.Trajectory.Cases

/-- The forecast field `F(T)` in cK/s. -/
def field : List Float :=
  [Float.ofBits 4630259922852790319, Float.ofBits 13784029660436487430, 0.0, 0.0,
    Float.ofBits 13568340877883533384]

/-- The conductor's start, 60 °C, cK. -/
def start : Float := 33315.0

/-- `T_max` of the line rating demo's test lines, 100 °C, cK. -/
def tMax : UInt64 := 37315

structure Input where
  c : List Float
  half : Float
  origin : Float := start
  rad : Float
  th : UInt64
  f : List Float := field
  n : UInt64 := 10
  h : Float := 60.0

/-- The forecast from `t` over `m` minutes in steps of 60 s with 10 coefficients. -/
def forecastFrom (t : Float) (m : Nat) : List Float := candidate field t 60.0 10 m

/-- The forecast from 60 °C over `m` minutes. -/
def forecast (m : Nat) : List Float := forecastFrom start m

/-- The cases: starts known to 0.1 °C and 0.5 °C over 30 min, the second too broad a tube for
`T_max`; point starts at the upper bounds of 0.5 °C and of 0.1 °C over 60 min; horizons of 10,
45, and 60 min; radii of 1 °C and 100 °C; a bound below the forecast; and
malformed inputs of each kind. -/
def inputs : List Input :=
  [{ c := forecast 30, half := 10.0, rad := 1000.0, th := tMax },
   { c := forecast 30, half := 50.0, rad := 1000.0, th := tMax },
   { c := forecast 30, half := 0.0, rad := 1000.0, th := tMax },
   { c := forecastFrom 33365.0 30, half := 0.0, rad := 1000.0, th := tMax, origin := 33365.0 },
   { c := forecastFrom 33325.0 60, half := 0.0, rad := 1000.0, th := tMax, origin := 33325.0 },
   { c := forecast 10, half := 10.0, rad := 1000.0, th := tMax },
   { c := forecast 45, half := 10.0, rad := 1000.0, th := tMax },
   { c := forecast 60, half := 10.0, rad := 1000.0, th := tMax },
   { c := forecast 30, half := 10.0, rad := 100.0, th := tMax },
   { c := forecast 30, half := 10.0, rad := 10000.0, th := tMax },
   { c := forecast 30, half := 0.0, rad := 1000.0, th := 36315 },
   { c := forecast 2, half := 0.0, rad := 1000.0, th := 9007199254740992 },
   { c := forecast 2, half := 0.0, rad := 1000.0, th := 9007199254740993 },
   { c := forecast 2, half := 0.0, rad := 1000.0, th := tMax, n := 0 },
   { c := [], half := 0.0, rad := 1000.0, th := tMax },
   { c := forecast 2, half := 0.0, rad := 1000.0, th := tMax, f := [0.0, nan] },
   { c := forecast 2, half := 0.0, rad := 1000.0, th := tMax, h := 0.0 },
   { c := forecast 2, half := -1.0, rad := 1000.0, th := tMax },
   { c := forecast 2, half := 0.0, rad := inf, th := tMax }]

/-- The case lines of the module `lineratingforecast`. -/
def lines : IO Unit := do
  for x in inputs do
    let lo := x.origin - x.half
    let hi := x.origin + x.half
    let r := gate x.f.toArray x.c.toArray x.n x.h lo hi x.rad x.th
    line "lineratingforecast" "gate" "list:i64,f64"
      [arrF x.f, arrF x.c, u x.n, fl x.h, fl lo, fl hi, fl x.rad, u x.th]
      s!"{r.1} {r.2.toBits}|2"

end Demos.LineRatingForecast.Cases
