module

public import Library.Numerics.Fourier.Fno.Program
public import Library.Numerics.Fourier.Layer.Program
public import TestSupport.Host

@[expose] public section

/-! The inputs of the verified compiler's cases of the small continuum Fourier neural operator, and
the case lines that native Lean computes for them.  A call leaves the host's arrays and the six
arrays of its result as the only live blocks. -/

namespace Library.Numerics.Fourier.Fno.Cases

open TestSupport.Host Library.Numerics.Interval.Jets Library.Numerics.Fourier.Layer

def mesh (n : Nat) (L : Float) : List Float :=
  (List.range (n + 1)).map fun i => L * i.toFloat / n.toFloat

/-- A synthetic weight in `[-1/2, 1/2]`, a multiple of `1/16`. -/
def wgt (seed i : Nat) : Float := ((((i * 37 + seed * 11) % 17 : Nat).toFloat) - 8.0) / 16.0

/-- The parameters of a layer `(kind, cin, cout, K)` with synthetic weights from `seed`: `W` and
`b` for kinds 0 and 2, and for kind 2 the multipliers, each divided by `2K + 1`. -/
def layerParams (seed : Nat) : Nat × Nat × Nat × Nat → List Float
  | (0, cin, cout, _) => (List.range (cout * cin + cout)).map (wgt seed)
  | (2, cin, cout, K) =>
    let m := 2 * K + 1
    (List.range (cout * cin + cout)).map (wgt seed) ++
      (List.range (2 * cout * cin * m)).map fun i => wgt (seed + 1) i / m.toFloat
  | _ => []

structure Net where
  layers : List (Nat × Nat × Nat × Nat)
  params : List Float

def net (seed : Nat) (layers : List (Nat × Nat × Nat × Nat)) : Net :=
  ⟨layers, (layers.zipIdx.map fun (l, k) => layerParams (seed + 3 * k) l).flatten⟩

def kindsOf (n : Net) : List UInt64 := n.layers.map fun (k, _, _, _) => UInt64.ofNat k
def widthsOf (n : Net) : List UInt64 :=
  match n.layers with
  | [] => [1]
  | (_, cin, _, _) :: _ => UInt64.ofNat cin :: n.layers.map fun (_, _, cout, _) => UInt64.ofNat cout
def modesOf (n : Net) : List UInt64 := n.layers.map fun (_, _, _, K) => UInt64.ofNat K

/-- One Fourier layer: lifting from 1 to 2 channels, a Fourier layer with modes `0, ±1`, tanh, and
projection to 1 channel. -/
def net1 : Net := net 1 [(0, 1, 2, 0), (2, 2, 2, 1), (1, 2, 2, 0), (0, 2, 1, 0)]

/-- Two Fourier layers with modes up to `±2`. -/
def net2 : Net := net 2 [(0, 1, 2, 0), (2, 2, 2, 2), (1, 2, 2, 0), (2, 2, 2, 2), (1, 2, 2, 0),
  (0, 2, 1, 0)]

/-- Three channels, with a last Fourier layer without activation. -/
def net3 : Net := net 3 [(0, 1, 3, 0), (2, 3, 3, 1), (1, 3, 3, 0), (2, 3, 1, 1)]

/-- No layer: the identity on one channel. -/
def net0 : Net := ⟨[], []⟩

def sinBoxes : List Float × List Float × List Float × List Float :=
  ([0.0, 0.0, 0.0], [0.0, 0.0, 0.0], [0.5, 0.0, -0.5], [0.5, 0.0, -0.5])

def jetsOut (r : JetVec) : String :=
  s!"{r.status} {arrOut (r.vlo.toList.map Float.toBits)} {arrOut (r.vhi.toList.map Float.toBits)} {arrOut (r.d1lo.toList.map Float.toBits)} {arrOut (r.d1hi.toList.map Float.toBits)} {arrOut (r.d2lo.toList.map Float.toBits)} {arrOut (r.d2hi.toList.map Float.toBits)}"

def vecKind : String := "list:i64,array-u64,array-u64,array-u64,array-u64,array-u64,array-u64"

def fnoLine (xs : List Float) (L : Float) (q : JetVec) (kinds widths modes : List UInt64)
    (P : List Float) : IO Unit :=
  let r := fno xs.toArray L q.vlo q.vhi q.d1lo q.d1hi q.d2lo q.d2hi kinds.toArray widths.toArray
    modes.toArray P.toArray
  line "fno" "fno" vecKind
    [arrF xs, fl L, arrF q.vlo.toList, arrF q.vhi.toList, arrF q.d1lo.toList, arrF q.d1hi.toList,
      arrF q.d2lo.toList, arrF q.d2hi.toList, arrU kinds, arrU widths, arrU modes, arrF P]
    s!"{jetsOut r}|17"

def netLine (xs : List Float) (q : JetVec) (n : Net) : IO Unit :=
  fnoLine xs 1.0 q (kindsOf n) (widthsOf n) (modesOf n) n.params

def lines : IO Unit := do
  let (crl, crh, cil, cih) := sinBoxes
  for k in [2, 4, 8] do
    let xs := mesh k 1.0
    let q := trigJets xs.toArray 1.0 crl.toArray crh.toArray cil.toArray cih.toArray
    line "fno" "trigJets" vecKind [arrF xs, fl 1.0, arrF crl, arrF crh, arrF cil, arrF cih]
      s!"{jetsOut q}|11"
  let xs := mesh 8 1.0
  let q := trigJets xs.toArray 1.0 crl.toArray crh.toArray cil.toArray cih.toArray
  for n in [net1, net2, net3, net0] do
    netLine xs q n
  let xs4 := mesh 4 1.0
  let q4 := trigJets xs4.toArray 1.0 crl.toArray crh.toArray cil.toArray cih.toArray
  netLine xs4 q4 net1
  -- overflow: a lifting weight of 1e300
  fnoLine xs 1.0 q (kindsOf net1) (widthsOf net1) (modesOf net1) (1e300 :: net1.params.tail)
  -- invalid inputs: an unsupported layer kind 3 in place of tanh, `widths` one short, a tanh layer
  -- that changes the channels, 1025 modes, one parameter short, a NaN parameter, no layer with
  -- 0 input channels, an input field one jet short, a mesh that does not start at 0, and a
  -- period of 0
  fnoLine xs 1.0 q [0, 2, 3, 0] (widthsOf net1) (modesOf net1) net1.params
  fnoLine xs 1.0 q (kindsOf net1) [1, 2, 2, 2] (modesOf net1) net1.params
  fnoLine xs 1.0 q (kindsOf net1) [1, 2, 2, 3, 1] (modesOf net1) net1.params
  fnoLine xs 1.0 q (kindsOf net1) (widthsOf net1) [0, 1025, 0, 0] net1.params
  fnoLine xs 1.0 q (kindsOf net1) (widthsOf net1) (modesOf net1) net1.params.dropLast
  fnoLine xs 1.0 q (kindsOf net1) (widthsOf net1) (modesOf net1) (nan :: net1.params.tail)
  fnoLine xs 1.0 q [] [0] [] []
  fnoLine xs 1.0 { q with vlo := q.vlo.pop } (kindsOf net1) (widthsOf net1) (modesOf net1)
    net1.params
  fnoLine (0.125 :: xs.tail) 1.0 q (kindsOf net1) (widthsOf net1) (modesOf net1) net1.params
  fnoLine (xs.map (· * 0.0)) 0.0 q (kindsOf net1) (widthsOf net1) (modesOf net1) net1.params

end Library.Numerics.Fourier.Fno.Cases
