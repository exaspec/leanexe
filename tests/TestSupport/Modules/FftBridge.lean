module

public import Library.Numerics.Fourier.Bridge.Program
public import TestSupport.Host

@[expose] public section

/-! The inputs of the verified compiler's cases of the bridge from the transform to the Fourier
coefficients, and the case lines that native Lean computes for them. -/

namespace Library.Numerics.Fourier.Bridge.Cases

open TestSupport.Host

/-- `n` complex samples `z(j/n)` of `z(s) = Σ cᵢ e^(2πi fᵢ s)` by the native cosine and sine. -/
def tones (n : Nat) (terms : List (Float × Int)) : List Float :=
  (List.range n).flatMap fun j =>
    let parts := terms.map fun (c, f) =>
      let θ := 6.283185307179586 * (Float.ofInt (f * j)) / n.toFloat
      (c * Float.cos θ, c * Float.sin θ)
    [parts.foldl (fun a p => a + p.1) 0.0, parts.foldl (fun a p => a + p.2) 0.0]

/-- A case: the samples, `L`, `K`, `M₂`, and `η`. -/
abbrev Case := List Float × Float × UInt64 × Float × Float

def maxF : Float := Float.ofBits 0x7FEFFFFFFFFFFFFF

/-- The cases: a cosine on 4 to 64 nodes, a constant, sums of tones on other periods, arbitrary
signals, `K` at 0 and at `N/2`, the moderate thresholds, a radius that overflows, a mass that the
transform rejects, and invalid lengths, values, `L`, `M₂`, `η`, and `K`. -/
def cases : List Case :=
  [([1.0, 0.0, 0.0, 0.0, -1.0, 0.0, 0.0, 0.0], 1.0, 1, 40.0, 0.0),
    (tones 8 [(0.5, 1), (0.5, -1)], 1.0, 2, 40.0, 1e-15),
    (tones 16 [(0.5, 1), (0.5, -1)], 1.0, 4, 40.0, 1e-15),
    (tones 64 [(0.5, 1), (0.5, -1)], 1.0, 8, 40.0, 1e-15),
    (tones 8 [(1.0, 0)], 1.0, 3, 0.0, 0.0),
    (tones 32 [(1.0, 0), (0.25, 2), (0.125, -3)], 2.5, 5, 30.0, 1e-14),
    (tones 16 [(2.0, 1), (-1.0, 3)], 6.0, 8, 400.0, 1e-13),
    ((Library.Numerics.Fourier.signal 16 3).toList, 1.0, 3, 100.0, 0.5),
    ((Library.Numerics.Fourier.signal 128 4).toList, 3.0, 10, 1.0, 0.0),
    (tones 4 [(1.0, 1)], 1.0, 0, 40.0, 0.0),
    (tones 2 [(1.0, 1)], 1.0, 1, 40.0, 0.0),
    (tones 1 [(3.0, 0)], 1.0, 0, 0.0, 0.0),
    (tones 8 [(0.5, 1), (0.5, -1)], 1267650600228229401496703205376.0, 2,
      1267650600228229401496703205376.0, 1267650600228229401496703205376.0),
    (tones 8 [(0.5, 1), (0.5, -1)], 1e300, 2, 1e300, 0.0),
    ([1e301, 0.0, 1e301, 0.0], 1.0, 1, 0.0, 0.0),
    ([maxF, 0.0, 0.0, 0.0], 1.0, 1, 0.0, 0.0),
    ([], 1.0, 0, 1.0, 0.0),
    ([1.0, 0.0, 2.0, 0.0, 3.0, 0.0], 1.0, 1, 1.0, 0.0),
    ([1.0, 0.0, 2.0], 1.0, 0, 1.0, 0.0),
    ([1.0, 0.0, nan, 0.0], 1.0, 1, 1.0, 0.0),
    ([1.0, 0.0, inf, 0.0], 1.0, 1, 1.0, 0.0),
    (tones 4 [(1.0, 1)], 0.0, 1, 1.0, 0.0),
    (tones 4 [(1.0, 1)], -1.0, 1, 1.0, 0.0),
    (tones 4 [(1.0, 1)], nan, 1, 1.0, 0.0),
    (tones 4 [(1.0, 1)], inf, 1, 1.0, 0.0),
    (tones 4 [(1.0, 1)], 1.0, 1, -1.0, 0.0),
    (tones 4 [(1.0, 1)], 1.0, 1, nan, 0.0),
    (tones 4 [(1.0, 1)], 1.0, 1, 1.0, -1e-300),
    (tones 4 [(1.0, 1)], 1.0, 1, 1.0, inf),
    (tones 4 [(1.0, 1)], 1.0, 3, 1.0, 0.0),
    (tones 4 [(1.0, 1)], 1.0, 0xFFFFFFFFFFFFFFFF, 1.0, 0.0),
    (tones 4 [(1.0, 1)], 1.0, 0x8000000000000000, 1.0, 0.0)]

def bitsOut (xs : Array Float) : String := arrOut (xs.toList.map Float.toBits)

def coeffsOut (r : Library.Numerics.Integration.Fourier.Coefficients) : String :=
  s!"{r.status} {bitsOut r.relo} {bitsOut r.rehi} {bitsOut r.imlo} {bitsOut r.imhi}"

/-- The blocks that a call leaves allocated and the most it allocates: the host's array and the
four arrays of the result; on valid input at most the transform's three arrays and the two arrays
of entries besides them. -/
def stats (c : Case) : String :=
  let (xs, L, K, M2, eta) := c
  if bridgeOk xs.toArray L K M2 eta then "|5|10" else "|5|5"

/-- The case lines of the module `fftbridge`. -/
def lines : IO Unit := do
  for c in cases do
    let (xs, L, K, M2, eta) := c
    line "fftbridge" "fftCoeffs" "list:i64,array-u64,array-u64,array-u64,array-u64"
      [arrF xs, fl L, u K, fl M2, fl eta]
      s!"{coeffsOut (fftCoeffs xs.toArray L K M2 eta)}{stats c}"

end Library.Numerics.Fourier.Bridge.Cases
