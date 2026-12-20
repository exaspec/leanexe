module

public import Examples.ExactBounds.Program

@[expose] public section

/-!
The inputs of the verified compiler's cases of `exactBounds`, as words.  `word n` is the word of
the 32-bit two's complement integer `n` in the low bits, and `unit` is the integer of 1.0, `2^16`.
The named cases cover the request's cases and edges, and the grids add every combination of a few
values of each argument.
-/

namespace Examples.ExactBounds

/-- The word of the 32-bit two's complement integer `n`, for `-2^31 ≤ n < 2^31`. -/
def word (n : Int) : UInt64 := (n % 4294967296).toNat.toUInt64

/-- The integer of 1.0. -/
def unit : Int := 65536

/-- The least and the greatest integers of an input, `-2^31` and `2^31 - 1`. -/
def least : Int := -2147483648
def most : Int := 2147483647

/-- A word whose high bits are set: the sign extension of -1.0. -/
def signExtended : UInt64 := 0xFFFFFFFFFFFF0000

/-- The named cases of `reluBounds`, `(l, u, a, b, c, d)`. -/
def reluNamed : List (UInt64 × UInt64 × UInt64 × UInt64 × UInt64 × UInt64) :=
  let w := word
  [ -- On `[-1, 1]` the lower line `x/2 + 1/4` passes at both ends and fails at 0: status 2.
    (w (-unit), w unit, w (unit / 2), w (unit / 4), w (unit / 2), w (unit / 2)),
    -- With `b = 0` the lower line meets `max 0 x` at 0 and the upper line meets it at both ends.
    (w (-unit), w unit, w (unit / 2), w 0, w (unit / 2), w (unit / 2)),
    -- Equality at every point: both lines are `x` on `[0, 2]`, and both are 0 on `[-2, 0]`.
    (w 0, w (2 * unit), w unit, w 0, w unit, w 0),
    (w (-2 * unit), w 0, w 0, w 0, w 0, w 0),
    -- Singleton intervals.
    (w 0, w 0, w (5 * unit), w 0, w (-3 * unit), w 0),
    (w 0, w 0, w (5 * unit), w 1, w (-3 * unit), w 0),
    (w (3 * unit / 2), w (3 * unit / 2), w unit, w 0, w 0, w (3 * unit / 2)),
    (w (3 * unit / 2), w (3 * unit / 2), w unit, w 0, w 0, w (3 * unit / 2 - 1)),
    (w (-unit), w (-unit), w unit, w unit, w 0, w 0),
    -- The upper line misses `max 0 x` at `u` by one unit.
    (w (-unit), w unit, w (unit / 2), w 0, w (unit / 2), w (unit / 2 - 1)),
    -- `b > 0` with 0 outside the interval, on each side: status 0.
    (w unit, w (2 * unit), w (unit / 2), w (unit / 4), w unit, w 0),
    (w (-2 * unit), w (-unit), w (unit / 4), w (unit / 4), w 0, w 0),
    -- `l > u`.
    (w unit, w (-unit), w 0, w 0, w 0, w 0),
    (w 1, w 0, w 0, w 0, w 0, w 0),
    -- High bits set in each argument, on a claim that would hold.
    (0x100000000, w unit, w 0, w 0, w unit, w 0),
    (w 0, 0x100000000 + 65536, w 0, w 0, w unit, w 0),
    (w 0, w unit, 0x8000000000000000, w 0, w unit, w 0),
    (w 0, w unit, w 0, 0xFFFFFFFFFFFFFFFF, w unit, w 0),
    (w 0, w unit, w 0, w 0, 0x100000000 + 65536, w 0),
    (w 0, w unit, w 0, w 0, w unit, 0x100000000),
    (signExtended, w unit, w 0, w 0, w unit, w unit),
    -- High bits on a false claim: status 3 takes precedence.
    (w (-unit), w unit, w (unit / 2), 0x100000000 + 16384, w (unit / 2), w (unit / 2)),
    -- Extremes of the inputs.
    (w least, w least, w least, w least, w most, w most),
    (w (least + 1), w most, w 0, w least, w unit, w most),
    (w least, w most, w 0, w least, w unit, w most),
    (w most, w most, w most, w least, w most, w most)]

/-- A grid of `reluBounds` cases: `l` and `u` among -1, 0, and 1, `a` and `c` among -1, 0, 1/2,
and 1, and `b` and `d` among -1/4, 0, and 1/4. -/
def reluGrid : List (UInt64 × UInt64 × UInt64 × UInt64 × UInt64 × UInt64) := Id.run do
  let ends := [-unit, 0, unit]
  let slopes := [-unit, 0, unit / 2, unit]
  let offsets := [-unit / 4, 0, unit / 4]
  let mut out := []
  for l in ends do
    for u in ends do
      for a in slopes do
        for b in offsets do
          for c in slopes do
            for d in offsets do
              out := (word l, word u, word a, word b, word c, word d) :: out
  return out.reverse

/-- The cases of `reluBounds`. -/
def reluSamples : List (UInt64 × UInt64 × UInt64 × UInt64 × UInt64 × UInt64) :=
  reluNamed ++ reluGrid

/-- The named cases of `lipschitzRange`, `(A, B, h, M)`. -/
def rangeNamed : List (UInt64 × UInt64 × UInt64 × UInt64) :=
  let w := word
  [ -- `A = 0`, `B = 1`, `h = 2`, `M = 1`: the range `[-1/2, 3/2]`.
    (w 0, w unit, w (2 * unit), w unit),
    -- The raw words `A = B = 0`, `H = M = 1`: the numerators -1 and 1.
    (w 0, w 0, w 1, w 1),
    -- Incompatible measurements: `|B - A| = 3 > M h = 2`.
    (w 0, w (3 * unit), w (2 * unit), w unit),
    -- `|B - A| = M h` exactly, in both directions, and one unit beyond.
    (w 0, w unit, w unit, w unit),
    (w unit, w 0, w unit, w unit),
    (w 0, w (unit + 1), w unit, w unit),
    (w (unit + 1), w 0, w unit, w unit),
    -- `h = 0`.
    (w (3 * unit / 2), w (3 * unit / 2), w 0, w (5 * unit)),
    (w unit, w (unit + 1), w 0, w (5 * unit)),
    (w unit, w unit, w 0, w 0),
    -- `M = 0`.
    (w (-5 * unit / 2), w (-5 * unit / 2), w (3 * unit), w 0),
    (w 0, w 1, w (3 * unit), w 0),
    -- Negative `h` or `M`, alone and with incompatible data: status 3.
    (w 0, w 0, w (-unit), w unit),
    (w 0, w 0, w unit, w (-1)),
    (w 0, w (3 * unit), w (-unit), w (-unit)),
    -- High bits set in each argument.
    (0x100000000, w 0, w unit, w unit),
    (w 0, 0x8000000000000000, w unit, w unit),
    (w 0, w 0, 0x100000000 + 65536, w unit),
    (w 0, w 0, w unit, 0xFFFFFFFFFFFFFFFF),
    (signExtended, signExtended, w unit, w unit),
    -- Extremes of the inputs and of the numerators.
    (w least, w most, w most, w most),
    (w least, w least, w most, w most),
    (w most, w most, w most, w most),
    (w least, w most, w most, w 1),
    (w least, w most, w 1, w most)]

/-- A grid of `lipschitzRange` cases: `A` and `B` among the extremes, -1, 0, the least positive
input, and 1, and `h` and `M` among -1, 0, the least positive input, 1, and the greatest input. -/
def rangeGrid : List (UInt64 × UInt64 × UInt64 × UInt64) := Id.run do
  let values := [least, -unit, 0, 1, unit, most]
  let scales := [-unit, 0, 1, unit, most]
  let mut out := []
  for a in values do
    for b in values do
      for h in scales do
        for m in scales do
          out := (word a, word b, word h, word m) :: out
  return out.reverse

/-- The cases of `lipschitzRange`. -/
def rangeSamples : List (UInt64 × UInt64 × UInt64 × UInt64) := rangeNamed ++ rangeGrid

end Examples.ExactBounds
