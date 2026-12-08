module

public import Library.Numerics.Trajectory.Program

@[expose] public section

/-!
The forecast gate.  It runs the trajectory checker `certify` on a forecast of the conductor
temperature, encloses the temperature at the forecast's end by the last segment's polynomial at
`h` widened by the last bound, and compares the enclosure's upper end with the snapshot's
temperature bound `th`, a word in cK.
-/

namespace Demos.LineRatingForecast

open Library.Numerics.Interval Library.Numerics.Polynomial Library.Numerics.Trajectory

/-- The forecast gate: status 1 for a malformed input or a bound `th` above `2 ^ 53`, 2 when the
checker does not certify every segment or the end's enclosure overflows, and otherwise the upper
end `B` of the enclosure of the temperature at the forecast's end, with status 0 when `B ≤ th`
and 3 when `B > th`. -/
def gate (f c : Array Float) (n : UInt64) (h lo hi rad : Float) (th : UInt64) : UInt64 × Float :=
  if th > 9007199254740992 then ((1 : UInt64), 0.0)
  else
    let r := certify f c n h lo hi rad
    if r.1 == 0 then
      let k := c.size.toUInt64 / n - 1
      let e := r.2[k.toNat]!
      let U := add (hornerI (segment c n k) (point h)) (make (-e) e)
      if U.status == 0 then
        if U.hi ≤ th.toFloat then ((0 : UInt64), U.hi) else ((3 : UInt64), U.hi)
      else ((2 : UInt64), 0.0)
    else (r.1, 0.0)

end Demos.LineRatingForecast
