module

public import Library.Numerics.Integration.Adaptive.Program
public import TestSupport.Host

@[expose] public section

/-! The inputs of the verified compiler's cases of the adaptive cover, and the case lines that
native Lean computes for them. -/

namespace Library.Numerics.Integration.Adaptive.Cases

open TestSupport.Host Library.Numerics.Interval

def maxF : Float := Float.ofBits 0x7FEFFFFFFFFFFFFF

/-- The cases of `integrateAdaptive`: polynomials of degree 0 to 6 with tolerances that the march
meets and does not meet, budgets of 0 and 1 steps, an interval of length 0, a tolerance of 0,
coefficients that overflow, and invalid input. -/
def cases : List (List Float × Float × Float × Float × UInt64) :=
  [([1.0], 0.0, 1.0, 1e-3, 16),
    ([0.0, 0.0, 0.0, 0.0, 1.0], 0.0, 1.0, 1e-6, 200),
    ([0.0, 0.0, 0.0, 0.0, 1.0], 0.0, 1.0, 1e-6, 3),
    ([1.0, -2.0, 3.0, 0.5, -1.0, 0.25, 0.125], -1.0, 2.0, 1e-4, 500),
    ([0.0, 0.0, 0.0, 0.0, 1.0], 0.0, 1.0, 1e-3, 0),
    ([0.0, 0.0, 0.0, 0.0, 1.0], 0.0, 1.0, 1e-3, 1),
    ([2.0, 1.0], 1.0, 1.0, 1e-3, 8),
    ([0.0, 0.0, 0.0, 0.0, 1.0], 0.0, 1.0, 0.0, 50),
    ([0.0, 0.0, 0.0, 0.0, maxF], 0.0, 2.0, 1.0, 20),
    ([], 0.0, 1.0, 1e-3, 8),
    ([1.0], 1.0, 0.0, 1e-3, 8),
    ([1.0], 0.0, 1.0, -1.0, 8),
    ([1.0, 0.0 / 0.0], 0.0, 1.0, 1e-3, 8),
    ([1.0], 0.0, 1.0, 1e-3, 1048577)]

def ivOut (X : Interval) : String := s!"{X.status} {X.lo.toBits} {X.hi.toBits}"

/-- The case lines of the module `libadaptive`: the result, the input array that stays allocated,
and no array that the call builds. -/
def lines : IO Unit := do
  for (c, a, b, tol, fuel) in cases do
    line "libadaptive" "integrateAdaptive" "list:i64,f64,f64"
      [arrF c, fl a, fl b, fl tol, u fuel]
      s!"{ivOut (integrateAdaptive c.toArray a b tol fuel)}|1|1"

end Library.Numerics.Integration.Adaptive.Cases
