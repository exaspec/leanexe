module

public import Library.Numerics.Poisson.Fno.Program
public import TestSupport.Modules.Fno

@[expose] public section

/-! The inputs of the verified compiler's cases of the network's Poisson checker, and the case
lines that native Lean computes for them.  A call allocates and releases the network's arrays and
leaves the host's eleven arrays as the only live blocks. -/

namespace Library.Numerics.Poisson.Fno.Cases

open TestSupport.Host Library.Numerics.Interval.Jets Library.Numerics.Fourier.Layer
open Library.Numerics.Fourier.Fno.Cases (Net net1 kindsOf widthsOf modesOf jetsOut vecKind sinBoxes)

/-- The mesh of `[0, L]` with `n` cells of width `L / n` and the point cells `[0, 0]` and
`[L, L]`. -/
def endsMesh (n : Nat) (L : Float) : List Float :=
  0.0 :: (List.range (n + 1)).map (fun i => L * i.toFloat / n.toFloat) ++ [L]

/-- The coefficient boxes of `sin(2πx) + cos(4πx)/2`: `ζ_(±1) = ∓i/2` and `ζ_(±2) = 1/4`. -/
def sinCosBoxes : List Float × List Float × List Float × List Float :=
  ([0.25, 0.0, 0.0, 0.0, 0.25], [0.25, 0.0, 0.0, 0.0, 0.25], [0.0, 0.5, 0.0, -0.5, 0.0],
    [0.0, 0.5, 0.0, -0.5, 0.0])

/-- The binary64 words nearest `1/(4π²)` and `1/(16π²)`. -/
def r1 : Float := Float.ofBits 0x3F99F02F6222C720
def r2 : Float := r1 / 4.0

/-- One Fourier layer with the multipliers `1/(4π²k²)` for `0 < |k| ≤ K`, `K` 1 or 2: the solution
operator of the periodic problem on mean-free forcings. -/
def exact (K : Nat) : Net :=
  if K == 1 then ⟨[(2, 1, 1, 1)], [0.0, 0.0, r1, 0.0, r1, 0.0, 0.0, 0.0]⟩
  else ⟨[(2, 1, 1, 2)], [0.0, 0.0, r2, r1, 0.0, r1, r2, 0.0, 0.0, 0.0, 0.0, 0.0]⟩

def reportKind : String := "list:i64,f64,f64,f64"

def checkLine (xs : List Float) (L : Float) (q : JetVec) (kinds widths modes : List UInt64)
    (P : List Float) (g₀ g₁ tol : Float) : IO Unit :=
  let r := fnoPoissonCheck xs.toArray L q.vlo q.vhi q.d1lo q.d1hi q.d2lo q.d2hi kinds.toArray
    widths.toArray modes.toArray P.toArray g₀ g₁ tol
  line "libpoissonfno" "fnoPoissonCheck" reportKind
    [arrF xs, fl L, arrF q.vlo.toList, arrF q.vhi.toList, arrF q.d1lo.toList, arrF q.d1hi.toList,
      arrF q.d2lo.toList, arrF q.d2hi.toList, arrU kinds, arrU widths, arrU modes, arrF P, fl g₀,
      fl g₁, fl tol]
    s!"{r.status} {r.bound.toBits} {r.residual.toBits} {r.boundary.toBits}|11"

def netLine (xs : List Float) (q : JetVec) (n : Net) (g₀ g₁ tol : Float) : IO Unit :=
  checkLine xs 1.0 q (kindsOf n) (widthsOf n) (modesOf n) n.params g₀ g₁ tol

def trigOf (xs : List Float) (boxes : List Float × List Float × List Float × List Float) :
    JetVec :=
  let (crl, crh, cil, cih) := boxes
  trigJets xs.toArray 1.0 crl.toArray crh.toArray cil.toArray cih.toArray

def lines : IO Unit := do
  for (n, boxes) in [(4, sinBoxes), (8, sinCosBoxes)] do
    let xs := endsMesh n 1.0
    let (crl, crh, cil, cih) := boxes
    line "libpoissonfno" "trigJets" vecKind [arrF xs, fl 1.0, arrF crl, arrF crh, arrF cil, arrF cih]
      s!"{jetsOut (trigOf xs boxes)}|11"
  let x4 := endsMesh 4 1.0
  let q4 := trigOf x4 sinBoxes
  let x16 := endsMesh 16 1.0
  let q16 := trigOf x16 sinBoxes
  let x8 := endsMesh 8 1.0
  let q8 := trigOf x8 sinBoxes
  let c8 := trigOf x8 sinCosBoxes
  -- the exact network for sin(2πx) at two tolerances and on a finer mesh, the exact network for
  -- the forcing with two modes, the network with zero and nonzero boundary values, the network
  -- without layers, and a mesh without point cells
  netLine x4 q4 (exact 1) 0.0 0.0 0.5
  netLine x4 q4 (exact 1) 0.0 0.0 0.25
  netLine x16 q16 (exact 1) 0.0 0.0 0.2
  netLine x8 c8 (exact 2) 0.0 0.0 1.0
  netLine x8 q8 net1 0.0 0.0 1.0
  netLine x8 q8 net1 0.25 (-0.5) 10.0
  netLine x8 q8 ⟨[], []⟩ 0.0 0.0 100.0
  let xm := Library.Numerics.Fourier.Fno.Cases.mesh 8 1.0
  netLine xm (trigOf xm sinBoxes) (exact 1) 0.0 0.0 1.0
  -- rejections: a lifting weight of 1e300, and boundary values near the largest float
  checkLine x8 1.0 q8 (kindsOf net1) (widthsOf net1) (modesOf net1) (1e300 :: net1.params.tail)
    0.0 0.0 1.0
  netLine x8 q8 (exact 1) 1.7e308 (-1.7e308) 1.0
  -- invalid input: two output channels, an unsupported kind, a NaN boundary value, an infinite
  -- tolerance, a period of 0, a mesh that does not start at 0, and a forcing one jet short
  checkLine x8 1.0 q8 [2] [1, 2] [1] ((exact 1).params ++ (exact 1).params) 0.0 0.0 1.0
  checkLine x8 1.0 q8 [0, 2, 3, 0] (widthsOf net1) (modesOf net1) net1.params 0.0 0.0 1.0
  netLine x8 q8 (exact 1) 0.0 nan 1.0
  netLine x8 q8 (exact 1) 0.0 0.0 inf
  checkLine (x8.map (· * 0.0)) 0.0 q8 [2] [1, 1] [1] (exact 1).params 0.0 0.0 1.0
  checkLine (0.125 :: x8.tail) 1.0 q8 [2] [1, 1] [1] (exact 1).params 0.0 0.0 1.0
  checkLine x8 1.0 { q8 with vlo := q8.vlo.pop } [2] [1, 1] [1] (exact 1).params 0.0 0.0 1.0

end Library.Numerics.Poisson.Fno.Cases
