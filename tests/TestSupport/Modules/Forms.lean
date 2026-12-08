module

public import Library.Numerics.Interval.AffineForms.Program
public import Library.Numerics.Interval.AffineForms.Tanh
public import TestSupport.Host

@[expose] public section

/-! The inputs of the verified compiler's cases of the affine forms, and the case lines that native
Lean computes for them. -/

namespace Library.Numerics.Interval.AffineForms.Cases

open TestSupport.Host

/-- The inputs of `formAffine`: `W`, `b`, `c`, `g`, `r`, `h`, `m`, `n`, and `p`.  The difference
`x - x` of two copies of one form, a layer of 2 outputs on 3 forms over 2 variables with mixed
signs and residuals, no outputs, no input forms, no variables, signed zeros and the smallest
subnormal, magnitudes near `2^330`, an overflowing center, an overflowing coefficient, and invalid
input: a negative residual radius, a negative half-width, a NaN weight, an infinite coefficient,
arrays of the wrong sizes, and dimensions whose sum reaches `2^29`. -/
def affines : List (List Float × List Float × List Float × List Float × List Float × List Float ×
    UInt64 × UInt64 × UInt64) :=
  [([1.0, -1.0], [0.0], [0.75, 0.75], [1.0, 1.0], [0.0, 0.0], [0.5], 1, 2, 1),
    ([2.0, -1.0, 0.5, 0.0, 3.0, -4.0], [0.5, -1.0], [0.1, -0.2, 0.3], [1.0, 0.0, -2.0, 0.25, 1.5, 0.5],
      [0.0, 0.125, 1e-3], [0.5, 2.0], 2, 3, 2),
    ([], [], [1.0], [1.0], [0.0], [0.5], 0, 1, 1),
    ([], [0.5, -0.25], [], [], [], [1.0], 2, 0, 1),
    ([3.0, -1.0], [1.0], [1.0, 2.0], [], [0.5, 0.25], [], 1, 2, 0),
    ([-0.0, 5e-324], [-0.0], [5e-324, -0.0], [-0.0, 5e-324], [0.0, -0.0], [1.0], 1, 2, 1),
    ([1e100, -1e100], [1e200], [1e100, 1e100], [1e100, -1e100], [1e100, 1e100], [1e50], 1, 2, 1),
    ([1e300], [0.0], [1e300], [1.0], [0.0], [1.0], 1, 1, 1),
    ([1e300], [0.0], [1.0], [1e300], [0.0], [1.0], 1, 1, 1),
    ([1.0], [0.0], [1.0], [1.0], [-1.0], [1.0], 1, 1, 1),
    ([1.0], [0.0], [1.0], [1.0], [1.0], [-0.5], 1, 1, 1),
    ([nan], [0.0], [1.0], [1.0], [0.0], [1.0], 1, 1, 1),
    ([1.0], [0.0], [1.0], [inf], [0.0], [1.0], 1, 1, 1),
    ([1.0, 1.0], [0.0], [1.0], [1.0], [0.0], [1.0], 1, 1, 1),
    ([1.0], [0.0], [1.0], [1.0, 2.0], [0.0], [1.0], 1, 1, 1),
    ([], [], [], [], [], [], 0, 268435456, 268435456)]

/-- The inputs of `formRange`: `c`, `g`, `r`, `h`, `m`, and `p`.  Two forms over two variables,
no forms, no variables, signed zeros, a radius that overflows, and invalid forms: a negative
half-width, a NaN residual radius, and arrays of the wrong sizes. -/
def ranges : List (List Float × List Float × List Float × List Float × UInt64 × UInt64) :=
  [([0.5, -1.0], [1.0, -0.5, 0.25, 2.0], [0.0, 0.125], [0.5, 0.25], 2, 2),
    ([], [], [], [1.0], 0, 1),
    ([1.0, -2.0], [], [0.5, 0.0], [], 2, 0),
    ([-0.0], [-0.0], [0.0], [5e-324], 1, 1),
    ([1.7e308], [1e308], [0.0], [1.0], 1, 1),
    ([1.0], [1.0], [0.0], [-1.0], 1, 1),
    ([1.0], [1.0], [nan], [1.0], 1, 1),
    ([1.0], [1.0, 2.0], [0.0], [1.0], 1, 1)]

/-- The inputs of `formTanh`: `c`, `g`, `r`, `h`, `m`, and `p`.  The identity form of `[1/4, 3/4]`,
two forms over two variables, a form across 0, forms in the saturated range of either sign, no
forms, no variables, a zero half-width, magnitudes near `2^400`, a range beyond `2^500`, a range that
overflows, and invalid forms: a negative residual radius, a NaN center, and arrays of the wrong
sizes. -/
def tanhs : List (List Float × List Float × List Float × List Float × UInt64 × UInt64) :=
  [([0.5], [1.0], [0.0], [0.25], 1, 1),
    ([0.5, -1.0], [1.0, 0.5, 0.0, 2.0], [0.0, 0.125], [0.25, 0.5], 2, 2),
    ([0.0], [1.0], [0.0], [2.0], 1, 1),
    ([25.0, -30.0], [1.0, 2.0], [0.5, 0.0], [1.0], 2, 1),
    ([], [], [], [1.0], 0, 1),
    ([1.0, -2.0], [], [0.5, 0.0], [], 2, 0),
    ([0.25], [3.0], [0.0], [0.0], 1, 1),
    ([1e120], [1e100], [0.0], [1e19], 1, 1),
    ([1e200], [1.0], [0.0], [1e160], 1, 1),
    ([1.7e308], [1.7e308], [0.0], [1.0], 1, 1),
    ([0.5], [1.0], [-1.0], [0.25], 1, 1),
    ([nan], [1.0], [0.0], [0.25], 1, 1),
    ([0.5], [1.0, 2.0], [0.0], [0.25], 1, 1)]

def arrOutF (xs : Array Float) : String := arrOut (xs.toList.map Float.toBits)

/-- The case lines of the module `libforms`.  A call of `formAffine` leaves allocated only the
host's six arrays and the three arrays of its result, and a call of `formRange` the host's four
arrays and the two arrays of its result, and a call of `formTanh` the host's four arrays and the
three arrays of its result, whatever the status. -/
def lines : IO Unit := do
  for (W, b, c, g, r, h, m, n, p) in affines do
    let o := formAffine W.toArray b.toArray c.toArray g.toArray r.toArray h.toArray m n p
    line "libforms" "formAffine" "list:i64,array-u64,array-u64,array-u64"
      [arrF W, arrF b, arrF c, arrF g, arrF r, arrF h, u m, u n, u p]
      s!"{o.status} {arrOutF o.c} {arrOutF o.g} {arrOutF o.r}|9"
  for (c, g, r, h, m, p) in ranges do
    let o := formRange c.toArray g.toArray r.toArray h.toArray m p
    line "libforms" "formRange" "list:i64,array-u64,array-u64"
      [arrF c, arrF g, arrF r, arrF h, u m, u p]
      s!"{o.status} {arrOutF o.lo} {arrOutF o.hi}|6"
  for (c, g, r, h, m, p) in tanhs do
    let o := formTanh c.toArray g.toArray r.toArray h.toArray m p
    line "libforms" "formTanh" "list:i64,array-u64,array-u64,array-u64"
      [arrF c, arrF g, arrF r, arrF h, u m, u p]
      s!"{o.status} {arrOutF o.c} {arrOutF o.g} {arrOutF o.r}|7"

end Library.Numerics.Interval.AffineForms.Cases
