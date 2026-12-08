module

public import Library.Numerics.Interval.Jets.Program
public import Library.Numerics.Interval.Jets.Layer
public import Library.Numerics.Interval.Jets.Sharp
public import TestSupport.Host

@[expose] public section

/-! The inputs of the verified compiler's cases of the jet family, and the case lines that native
Lean computes for them. -/

namespace Library.Numerics.Interval.Jets.Cases

open TestSupport.Host Library.Numerics.Interval

def iv (lo hi : Float) : Interval := ⟨0, lo, hi⟩

/-- The jets of the cases: the identity and its square on cells of either sign and across zero,
constants, a jet of `sin` on `[0, 1]`, a zero-width jet, wide and tiny ends, a rejected component,
a NaN or infinite end, ends in the wrong order, and magnitudes near and beyond `2^200` and the
overflow threshold. -/
def jets : List Jet2 :=
  [⟨iv 1.0 2.0, iv 1.0 1.0, iv 0.0 0.0⟩, ⟨iv (-2.0) (-1.0), iv 1.0 1.0, iv 0.0 0.0⟩,
    ⟨iv (-0.5) 0.25, iv 1.0 1.0, iv 0.0 0.0⟩, ⟨iv 1.0 4.0, iv 2.0 4.0, iv 2.0 2.0⟩,
    ⟨iv 3.0 3.0, iv 0.0 0.0, iv 0.0 0.0⟩, ⟨iv (-0.0) 0.0, iv (-0.0) 0.0, iv 0.0 (-0.0)⟩,
    ⟨iv 0.0 0.8414709848078966, iv 0.5403023058681397 1.0, iv (-0.8414709848078966) 0.0⟩,
    ⟨iv 0.1 0.1, iv (-3.0) 7.0, iv (-1e-300) 1e-300⟩, ⟨iv 5e-324 1e-323, iv 0.0 5e-324, iv 1.0 1.0⟩,
    ⟨iv (-1e200) 1e200, iv 1e100 1e150, iv (-1.0) 1.0⟩,
    ⟨iv 1.6e60 1.6e60, iv 1.6e60 1.6e60, iv 1.6e60 1.6e60⟩,
    ⟨iv 1e300 1e300, iv 1.0 1.0, iv 0.0 0.0⟩, ⟨⟨1, 0.0, 0.0⟩, iv 1.0 1.0, iv 0.0 0.0⟩,
    ⟨iv nan 1.0, iv 1.0 1.0, iv 0.0 0.0⟩, ⟨iv 1.0 2.0, iv 1.0 inf, iv 0.0 0.0⟩,
    ⟨iv 2.0 1.0, iv 1.0 1.0, iv 0.0 0.0⟩]

/-- Further operands of `jetTanh`: the identity near 0 and in the saturated range of either sign,
a value interval that crosses 0, tiny and wide derivative intervals, and ends near `2^200`. -/
def tanhJets : List Jet2 :=
  [⟨iv (-0.125) 0.125, iv 1.0 1.0, iv 0.0 0.0⟩, ⟨iv 20.0 21.0, iv 2.0 2.0, iv 0.0 0.0⟩,
    ⟨iv (-30.0) (-25.0), iv (-1.0) 3.0, iv 0.5 0.5⟩, ⟨iv (-2.0) 3.0, iv 0.0 1e-300, iv 0.0 0.0⟩,
    ⟨iv 0.5 0.75, iv (-1e200) 1e200, iv (-1e200) 1e200⟩, ⟨iv 1e300 1e300, iv 1.0 1.0, iv 0.0 0.0⟩,
    ⟨iv (-inf) inf, iv 1.0 1.0, iv 0.0 0.0⟩]

/-- Further operands of `jetTanhSharp`: value intervals whose tanh holds `1/√3`, `-1/√3`, both and
0, or lies at the edge of the bracket of `1/√3`; second derivatives that are not zero; and a value
interval far beyond the range of `tanh` with small derivatives. -/
def sharpJets : List Jet2 :=
  [⟨iv 0.6 0.7, iv 1.0 1.0, iv 0.0 0.0⟩, ⟨iv (-0.7) (-0.6), iv (-1.0) 2.0, iv (-3.0) 1.0⟩,
    ⟨iv 0.55 1.3, iv 1.0 1.0, iv (-10.0) 10.0⟩, ⟨iv (-1.0) 1.0, iv 0.5 0.5, iv 0.25 0.25⟩,
    ⟨iv 0.6584789484624083 0.6584789484624085, iv 1.0 1.0, iv 0.0 0.0⟩,
    ⟨iv 0.1 0.2, iv 1.0 1.0, iv 0.0 0.0⟩, ⟨iv (-1e300) 1e300, iv 1.0 1.0, iv 1.0 1.0⟩]

def ivArgs (i : Interval) : List String := [u i.status, fl i.lo, fl i.hi]

def jetArgs (j : Jet2) : List String := ivArgs j.val ++ ivArgs j.d1 ++ ivArgs j.d2

def ivOut (i : Interval) : String := s!"{i.status} {i.lo.toBits} {i.hi.toBits}"

def jetOut (j : Jet2) : String := s!"{ivOut j.val} {ivOut j.d1} {ivOut j.d2}"

def jetKind : String := "list:i64,f64,f64,i64,f64,f64,i64,f64,f64"

/-- The constants of the cases. -/
def consts : List Float := [0.0, -0.0, 1.0, -2.5, 5e-324, 1.7976931348623157e308, inf, -inf, nan]

/-- The inputs of `jetAffine`: `W`, `b`, the six arrays of the boxes, `m`, and `n`.  A layer of 2
outputs on 3 jets with mixed signs, one output on one jet, no outputs, no inputs, a box with
`lo > hi`, a derivative box of the wrong length, a NaN weight, a weight matrix of the wrong size,
an overflowing product, and dimensions whose product wraps. -/
def affines : List (List Float × List Float × List Float × List Float × List Float × List Float ×
    List Float × List Float × UInt64 × UInt64) :=
  [([2.0, -1.0, 0.5, 0.0, 3.0, -4.0], [0.5, -1.0], [0.0, 1.0, -1.0], [1.0, 2.0, 1.0],
      [1.0, 0.0, -2.0], [1.0, 0.5, 2.0], [0.0, -1.0, 0.0], [0.0, 1.0, 0.25], 2, 3),
    ([3.0], [1.0], [-1.0], [2.0], [1.0], [1.0], [0.0], [0.0], 1, 1),
    ([], [], [1.0], [2.0], [0.0], [0.0], [0.0], [0.0], 0, 1),
    ([], [0.5, 0.25], [], [], [], [], [], [], 2, 0),
    ([1.0, 1.0], [0.0], [2.0, 0.0], [1.0, 1.0], [0.0, 0.0], [0.0, 0.0], [0.0, 0.0], [0.0, 0.0], 1, 2),
    ([1.0, 1.0], [0.0], [0.0, 0.0], [1.0, 1.0], [0.0], [0.0], [0.0, 0.0], [0.0, 0.0], 1, 2),
    ([nan, 1.0], [0.0], [0.0, 0.0], [1.0, 1.0], [0.0, 0.0], [0.0, 0.0], [0.0, 0.0], [0.0, 0.0], 1, 2),
    ([1.0, 1.0, 1.0], [0.0], [0.0, 0.0], [1.0, 1.0], [0.0, 0.0], [0.0, 0.0], [0.0, 0.0], [0.0, 0.0],
      1, 2),
    ([1e300, 1.0], [0.0], [1e300, 0.0], [1e300, 1.0], [0.0, 0.0], [0.0, 0.0], [0.0, 0.0], [0.0, 0.0],
      1, 2),
    ([1.0], [0.0], [0.0], [1.0], [0.0], [0.0], [0.0], [0.0], 4294967296, 1)]

/-- The inputs of `jetTanhVec`: the six arrays of the boxes and `n`.  Three jets across 0, in the
saturated range, and with a zero-width box; no jets; signed zeros and the smallest subnormal; a
value end of `10^300` with small derivatives; derivative ends that overflow; a box with `lo > hi`;
arrays of the wrong length; a NaN end; and an infinite end. -/
def tanhVecs : List (List Float × List Float × List Float × List Float × List Float × List Float ×
    UInt64) :=
  [([-0.5, 20.0, 1.0], [0.25, 21.0, 1.0], [1.0, -1.0, 0.0], [1.0, 3.0, 0.0], [0.0, 0.5, 0.0],
      [0.0, 0.5, 0.0], 3),
    ([], [], [], [], [], [], 0),
    ([-0.0, 5e-324], [0.0, 5e-324], [-0.0, 0.0], [0.0, 1.0], [0.0, -0.0], [0.0, 0.0], 2),
    ([1e300], [1e300], [1.0], [2.0], [0.0], [1.0], 1),
    ([0.0], [0.0], [-1e200], [1e200], [1e300], [1e300], 1),
    ([1.0], [0.5], [0.0], [0.0], [0.0], [0.0], 1),
    ([0.0, 1.0], [0.0], [0.0, 0.0], [0.0, 0.0], [0.0, 0.0], [0.0, 0.0], 2),
    ([nan], [1.0], [0.0], [0.0], [0.0], [0.0], 1),
    ([0.0], [inf], [0.0], [0.0], [0.0], [0.0], 1)]

def arrOutF (xs : Array Float) : String := arrOut (xs.toList.map Float.toBits)

/-- The case lines of the module `libjets`.  `jetConst`, `jetAdd`, `jetMul`, `jetTanh`, and
`jetTanhSharp` allocate nothing,
a call of `jetAffine` or `jetLayer` leaves allocated only the host's eight arrays and the six arrays
of its result, and a call of `jetTanhVec` the host's six arrays and the six of its result, whatever
the status. -/
def lines : IO Unit := do
  for c in consts do
    line "libjets" "jetConst" jetKind [fl c] s!"{jetOut (jetConst c)}|0|0"
  for A in jets do
    for B in jets do
      line "libjets" "jetAdd" jetKind (jetArgs A ++ jetArgs B) s!"{jetOut (jetAdd A B)}|0|0"
      line "libjets" "jetMul" jetKind (jetArgs A ++ jetArgs B) s!"{jetOut (jetMul A B)}|0|0"
  for Z in jets ++ tanhJets do
    line "libjets" "jetTanh" jetKind (jetArgs Z) s!"{jetOut (jetTanh Z)}|0|0"
  for Z in jets ++ tanhJets ++ sharpJets do
    line "libjets" "jetTanhSharp" jetKind (jetArgs Z) s!"{jetOut (jetTanhSharp Z)}|0|0"
  for (W, b, vlo, vhi, d1lo, d1hi, d2lo, d2hi, m, n) in affines do
    let r := jetAffine W.toArray b.toArray vlo.toArray vhi.toArray d1lo.toArray d1hi.toArray
      d2lo.toArray d2hi.toArray m n
    line "libjets" "jetAffine" "list:i64,array-u64,array-u64,array-u64,array-u64,array-u64,array-u64"
      [arrF W, arrF b, arrF vlo, arrF vhi, arrF d1lo, arrF d1hi, arrF d2lo, arrF d2hi, u m, u n]
      s!"{r.status} {arrOutF r.vlo} {arrOutF r.vhi} {arrOutF r.d1lo} {arrOutF r.d1hi} {arrOutF r.d2lo} {arrOutF r.d2hi}|14"
    let l := jetLayer W.toArray b.toArray vlo.toArray vhi.toArray d1lo.toArray d1hi.toArray
      d2lo.toArray d2hi.toArray m n
    line "libjets" "jetLayer" "list:i64,array-u64,array-u64,array-u64,array-u64,array-u64,array-u64"
      [arrF W, arrF b, arrF vlo, arrF vhi, arrF d1lo, arrF d1hi, arrF d2lo, arrF d2hi, u m, u n]
      s!"{l.status} {arrOutF l.vlo} {arrOutF l.vhi} {arrOutF l.d1lo} {arrOutF l.d1hi} {arrOutF l.d2lo} {arrOutF l.d2hi}|14"
  for (vlo, vhi, d1lo, d1hi, d2lo, d2hi, n) in tanhVecs do
    let r := jetTanhVec vlo.toArray vhi.toArray d1lo.toArray d1hi.toArray d2lo.toArray
      d2hi.toArray n
    line "libjets" "jetTanhVec" "list:i64,array-u64,array-u64,array-u64,array-u64,array-u64,array-u64"
      [arrF vlo, arrF vhi, arrF d1lo, arrF d1hi, arrF d2lo, arrF d2hi, u n]
      s!"{r.status} {arrOutF r.vlo} {arrOutF r.vhi} {arrOutF r.d1lo} {arrOutF r.d1hi} {arrOutF r.d2lo} {arrOutF r.d2hi}|12"

end Library.Numerics.Interval.Jets.Cases
