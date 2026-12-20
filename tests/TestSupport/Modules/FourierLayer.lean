module

public import Library.Numerics.Fourier.Layer.Program
public import TestSupport.Host

@[expose] public section

/-! The inputs of the verified compiler's cases of the continuum Fourier layer, and the case lines
that native Lean computes for them.  A call leaves the host's arrays and the six arrays of its
result as the only live blocks. -/

namespace Library.Numerics.Fourier.Layer.Cases

open TestSupport.Host Library.Numerics.Interval.Jets

def mesh (n : Nat) (L : Float) : List Float :=
  (List.range (n + 1)).map fun i => L * i.toFloat / n.toFloat

/-- The coefficient boxes of the inputs: `sin(2πx)`; `sin(2πx)` with the grid-blind perturbation
`θ (ε/2)(1 - cos(2πNx))` for every `θ ∈ [0, 1]`, `ε = 1/5`, `N = 4`; and a constant. -/
def sinBoxes : List Float × List Float × List Float × List Float :=
  ([0.0, 0.0, 0.0], [0.0, 0.0, 0.0], [0.5, 0.0, -0.5], [0.5, 0.0, -0.5])

def pertBoxes : List Float × List Float × List Float × List Float :=
  ([-0.05, 0.0, 0.0, 0.0, 0.0, 0.0, 0.0, 0.0, -0.05],
   [0.0, 0.0, 0.0, 0.0, 0.1, 0.0, 0.0, 0.0, 0.0],
   [0.0, 0.0, 0.0, 0.5, 0.0, -0.5, 0.0, 0.0, 0.0],
   [0.0, 0.0, 0.0, 0.5, 0.0, -0.5, 0.0, 0.0, 0.0])

def constBoxes : List Float × List Float × List Float × List Float := ([0.75], [0.75], [0.0], [0.0])

def jetsOut (r : JetVec) : String :=
  s!"{r.status} {arrOut (r.vlo.toList.map Float.toBits)} {arrOut (r.vhi.toList.map Float.toBits)} {arrOut (r.d1lo.toList.map Float.toBits)} {arrOut (r.d1hi.toList.map Float.toBits)} {arrOut (r.d2lo.toList.map Float.toBits)} {arrOut (r.d2hi.toList.map Float.toBits)}"

def vecKind : String := "list:i64,array-u64,array-u64,array-u64,array-u64,array-u64,array-u64"

/-- The meshes, boxes, weights, and multipliers of the layer cases: the one-mode example on 2, 4,
and 8 cells, the perturbation family on 8 cells with `R_0 = 1` and `R_(±1) = 1/2`, a constant input
with `K = 0`, and complex multipliers. -/
def layers : List (List Float × Float × (List Float × List Float × List Float × List Float) ×
    Float × Float × List Float × List Float) :=
  [(mesh 2 1.0, 1.0, sinBoxes, 0.5, 0.0, [0.5, 1.0, 0.5], [0.0, 0.0, 0.0]),
   (mesh 4 1.0, 1.0, sinBoxes, 0.5, 0.0, [0.5, 1.0, 0.5], [0.0, 0.0, 0.0]),
   (mesh 8 1.0, 1.0, sinBoxes, -1.0, 0.25, [0.5, 1.0, 0.5], [0.0, 0.0, 0.0]),
   (mesh 8 1.0, 1.0, pertBoxes, 0.5, 0.0, [0.5, 1.0, 0.5], [0.0, 0.0, 0.0]),
   (mesh 4 2.0, 2.0, constBoxes, 2.0, -1.0, [0.5], [0.0]),
   (mesh 4 1.0, 1.0, sinBoxes, 0.5, 0.0, [0.25, 1.0, 0.25], [0.25, 0.0, -0.25]),
   (mesh 4 1.0, 1.0, sinBoxes, 1e300, 0.0, [0.5, 1.0, 0.5], [0.0, 0.0, 0.0]),
   (mesh 4 1.0, 1.0, sinBoxes, 0.5, 0.0, [1e300, 1.0, 1e300], [0.0, 0.0, 0.0])]

def layerLine (xs : List Float) (q : JetVec) (L w b : Float) (rre rim : List Float) : IO Unit :=
  let r := fourierLayer xs.toArray q.vlo q.vhi q.d1lo q.d1hi q.d2lo q.d2hi L w b rre.toArray
    rim.toArray
  line "fourierlayer" "fourierLayer" vecKind
    [arrF xs, arrF q.vlo.toList, arrF q.vhi.toList, arrF q.d1lo.toList, arrF q.d1hi.toList,
      arrF q.d2lo.toList, arrF q.d2hi.toList, fl L, fl w, fl b, arrF rre, arrF rim]
    s!"{jetsOut r}|15"

def lines : IO Unit := do
  for (xs, L, (crl, crh, cil, cih), _, _, _, _) in layers do
    let q := trigJets xs.toArray L crl.toArray crh.toArray cil.toArray cih.toArray
    line "fourierlayer" "trigJets" vecKind [arrF xs, fl L, arrF crl, arrF crh, arrF cil, arrF cih]
      s!"{jetsOut q}|11"
  -- invalid inputs of `trigJets`: meshes of one and of no point, an unordered mesh, a NaN point,
  -- `L` of 0 and NaN, an even number of coefficients, a reversed box, and a NaN box end
  for (xs, L, (crl, crh, cil, cih)) in
      [([0.0], 1.0, sinBoxes), ([], 1.0, sinBoxes), ([0.0, 0.75, 0.5, 1.0], 1.0, sinBoxes),
       ([0.0, nan, 1.0], 1.0, sinBoxes), (mesh 4 1.0, 0.0, sinBoxes),
       (mesh 4 1.0, nan, sinBoxes),
       (mesh 4 1.0, 1.0, ([0.0, 0.0], [0.0, 0.0], [0.5, 0.0], [0.5, 0.0])),
       (mesh 4 1.0, 1.0, ([0.0, 0.0, 0.0], [0.0, 0.0, 0.0], [0.5, 0.0, -0.5], [0.4, 0.0, -0.5])),
       (mesh 4 1.0, 1.0, ([0.0, 0.0, 0.0], [0.0, nan, 0.0], [0.5, 0.0, -0.5], [0.5, 0.0, -0.5]))] do
    let q := trigJets xs.toArray L crl.toArray crh.toArray cil.toArray cih.toArray
    line "fourierlayer" "trigJets" vecKind [arrF xs, fl L, arrF crl, arrF crh, arrF cil, arrF cih]
      s!"{jetsOut q}|11"
  for (xs, L, (crl, crh, cil, cih), w, b, rre, rim) in layers do
    let q := trigJets xs.toArray L crl.toArray crh.toArray cil.toArray cih.toArray
    layerLine xs q L w b rre rim
  let xs := mesh 4 1.0
  let q := trigJets xs.toArray 1.0 #[0.0, 0.0, 0.0] #[0.0, 0.0, 0.0] #[0.5, 0.0, -0.5]
    #[0.5, 0.0, -0.5]
  -- invalid inputs: a mesh that does not start at 0 or end at L, L of 0, NaN, and below 0, a
  -- reversed or NaN input jet, arrays of unequal lengths, an even number of multipliers, a NaN
  -- multiplier, and a NaN weight or bias
  layerLine (0.125 :: xs.tail) q 1.0 0.5 0.0 [0.5, 1.0, 0.5] [0.0, 0.0, 0.0]
  layerLine xs q 2.0 0.5 0.0 [0.5, 1.0, 0.5] [0.0, 0.0, 0.0]
  layerLine (xs.map (· * 0.0)) q 0.0 0.5 0.0 [0.5, 1.0, 0.5] [0.0, 0.0, 0.0]
  layerLine xs q nan 0.5 0.0 [0.5, 1.0, 0.5] [0.0, 0.0, 0.0]
  layerLine xs { q with vlo := q.vhi, vhi := q.vlo } 1.0 0.5 0.0 [0.5, 1.0, 0.5] [0.0, 0.0, 0.0]
  layerLine xs { q with d2hi := q.d2hi.set! 0 nan } 1.0 0.5 0.0 [0.5, 1.0, 0.5] [0.0, 0.0, 0.0]
  layerLine xs { q with d1lo := q.d1lo.pop } 1.0 0.5 0.0 [0.5, 1.0, 0.5] [0.0, 0.0, 0.0]
  layerLine xs q 1.0 0.5 0.0 [0.5, 1.0] [0.0, 0.0]
  layerLine xs q 1.0 0.5 0.0 [0.5, nan, 0.5] [0.0, 0.0, 0.0]
  layerLine xs q 1.0 nan 0.0 [0.5, 1.0, 0.5] [0.0, 0.0, 0.0]
  layerLine xs q 1.0 0.5 inf [0.5, 1.0, 0.5] [0.0, 0.0, 0.0]

end Library.Numerics.Fourier.Layer.Cases
