module

public import Library.Numerics.Fourier.Lift.Program
public import Library.Numerics.Fourier.Fno.Program
public import Library.Numerics.Poisson.Comparison.Program

@[expose] public section

/-!
A checker of the error of a learned operator for the Dirichlet problem `-u'' = a` on `(0, 1)` with
zero boundary values and the forcing `a(x) = sin 2πx + cos(4πx)/2`.  The operator is the Fourier
network of seven layers whose 1,177 parameter words `P` the caller supplies: an affine map from 1 to
8 channels, tanh, an affine map from 8 to 4, a Fourier layer of 4 channels with the modes
`-16, …, 16`, an affine map from 4 to 8, tanh, and an affine map from 8 to 1.  The other inputs are
proposals `lo` and `up` of lower and upper values of the solution at the `m + 1` nodes `i / m`, and
the number `N` of samples of the lift's coefficients.

The checker validates the sizes first and then the words.  It computes the Fourier coefficients of
the four lifted channels once with the lift's `liftCoeffsWith`, and the network's jets on the `2m + 1`
cells of the mesh `0, 0, 1/m, 1/m, …, 1, 1`, whose even cells are the nodes and whose odd cells are
the closed cells `[j/m, (j+1)/m]`: the lift's `liftJetWith` for the first three layers, the
network's `affineCell` and `spectralCell` with those coefficients for the Fourier layer, and the
network's affine and tanh cells for the last three.  The forcing's jets on the closed cells give the
forcing's enclosures, the output's second-derivative intervals on the closed cells and its value
intervals on the nodes give the candidate's, and the comparison checker's `poissonCompare` decides
the proposals and returns the report.  Status 1 means invalid input and 3 a rejected step before the
comparison, each with node 0 and zero words; otherwise the report is the comparison's.
-/

namespace Library.Numerics.Poisson.Learned

open Library.Numerics.Bounds Library.Numerics.Interval Library.Numerics.Interval.Jets
open Library.Numerics.Fourier.Lift (liftCoeffsWith liftJetWith forcingJetWith)
open Library.Numerics.Fourier.Fno (affineCell spectralCell)
open Library.Numerics.Integration.Fourier (Coefficients)
open Library.Numerics.Poisson.Comparison (Report poissonCompare comparisonFinite ordered)

/-- `m` is a power of two from 1 to 256. -/
def cellCountOk (m : UInt64) : Bool :=
  m == 1 || m == 2 || m == 4 || m == 8 || m == 16 || m == 32 || m == 64 || m == 128 || m == 256

/-- `N` is a power of two from 32 to 2048. -/
def sampleCountOk (N : UInt64) : Bool :=
  N == 32 || N == 64 || N == 128 || N == 256 || N == 512 || N == 1024 || N == 2048

/-- The sizes: 1,177 parameter words, proposals of one size `m + 1` with `cellCountOk m`, and
`sampleCountOk N`.  The test reads no element. -/
def shapeOk (P lo up : Array Float) (N : UInt64) : Bool :=
  P.size.toUInt64 == 1177 && up.size.toUInt64 == lo.size.toUInt64 &&
    cellCountOk (lo.size.toUInt64 - 1) && sampleCountOk N

/-- The words: finite parameters and proposals, `lo ≤ up` at each node, and proposals that bracket
0 at both ends. -/
def entriesOk (P lo up : Array Float) : Bool :=
  let m := lo.size.toUInt64 - 1
  comparisonFinite P && comparisonFinite lo && comparisonFinite up && ordered lo up &&
    lo[(0 : UInt64).toNat]! ≤ 0.0 && 0.0 ≤ up[(0 : UInt64).toNat]! && lo[m.toNat]! ≤ 0.0 &&
    0.0 ≤ up[m.toNat]!

/-- The `2m + 2` points of the mesh: point `k` is `⌊k / 2⌋ / m`, so that cell `2i` is the node
`i / m` and cell `2i + 1` the closed cell `[i/m, (i+1)/m]`. -/
def meshPoints (m : UInt64) : Array Float :=
  LeanExe.build (2 * m + 2) fun k => (k / 2).toFloat / m.toFloat

/-- The jets of the four lifted channels on one cell, with the status of the lift. -/
structure LiftCell where
  status : UInt64
  c0 : Jet2
  c1 : Jet2
  c2 : Jet2
  c3 : Jet2
  deriving Inhabited

/-- The jet of channel `c`. -/
def LiftCell.chan (r : LiftCell) (c : UInt64) : Jet2 :=
  if c == 0 then r.c0 else if c == 1 then r.c1 else if c == 2 then r.c2 else r.c3

/-- The four channels' jets of a result of `liftJetWith`. -/
def liftCell (Z : JetVec) : LiftCell :=
  ⟨Z.status, jetAt Z.vlo Z.vhi Z.d1lo Z.d1hi Z.d2lo Z.d2hi 0,
    jetAt Z.vlo Z.vhi Z.d1lo Z.d1hi Z.d2lo Z.d2hi 1, jetAt Z.vlo Z.vhi Z.d1lo Z.d1hi Z.d2lo Z.d2hi 2,
    jetAt Z.vlo Z.vhi Z.d1lo Z.d1hi Z.d2lo Z.d2hi 3⟩

/-- The field of the four lifted channels on the `n` cells of the mesh `xs`, channel `c` of cell
`k` at position `c n + k`: `liftJetWith` once on each cell, and status 1 with empty arrays when a
cell's lift or a jet is not accepted. -/
def liftedField (inv half : Array UInt64) (P xs : Array Float) (n : UInt64) : JetVec :=
  let cells := LeanExe.build n fun k =>
    liftCell (liftJetWith inv half P xs[k.toNat]! xs[(k + 1).toNat]!)
  if LeanExe.loop n true fun k ok => ok && cells[k.toNat]!.status == 0 then
    collectJets (LeanExe.build (4 * n) fun p => cells[(p % n).toNat]!.chan (p / n)) (4 * n)
  else ⟨1, #[], #[], #[], #[], #[], #[]⟩

/-- The Fourier layer on the field of four channels: on each cell, the affine row of `W` at 52 and
the bias at 68 plus the spectral term with the multipliers at 72, from the coefficient arrays
`relo`, `rehi`, `imlo`, and `imhi` of the four channels, as in the network's `layerJets`. -/
def fourierField (inv half : Array UInt64) (xs P relo rehi imlo imhi : Array Float)
    (vlo vhi d1lo d1hi d2lo d2hi : Array Float) (n : UInt64) : JetVec :=
  collectJets (LeanExe.build (4 * n) fun k =>
    jetAdd (affineCell P 52 4 4 vlo vhi d1lo d1hi d2lo d2hi n (k / n) (k % n))
      (spectralCell inv half xs 1.0 P 72 4 4 16 relo rehi imlo imhi (k / n) (k % n))) (4 * n)

/-- An affine layer from `cin` to `cout` channels with its parameters at `off`, the network's affine
branch of `layerJets`. -/
def affineLayer (P : Array Float) (off cin cout : UInt64) (vlo vhi d1lo d1hi d2lo d2hi : Array Float)
    (n : UInt64) : JetVec :=
  collectJets (LeanExe.build (cout * n) fun k =>
    affineCell P off cin cout vlo vhi d1lo d1hi d2lo d2hi n (k / n) (k % n)) (cout * n)

/-- The tanh layer on `c` channels, the network's tanh branch of `layerJets`. -/
def tanhLayer (vlo vhi d1lo d1hi d2lo d2hi : Array Float) (c n : UInt64) : JetVec :=
  collectJets (LeanExe.build (c * n) fun k => jetTanh (jetAt vlo vhi d1lo d1hi d2lo d2hi k)) (c * n)

/-- The six arrays that the checker passes to `poissonCompare`, with a status: the forcing's
enclosures on the `m` cells, the candidate's second derivative on them, and the candidate at the
`m + 1` nodes. -/
structure Enclosed where
  status : UInt64
  aLo : Array Float
  aHi : Array Float
  dLo : Array Float
  dHi : Array Float
  vLo : Array Float
  vHi : Array Float
  deriving Inhabited

/-- The enclosures on `m` cells from the parameters and `N` samples: status 0 with the six arrays,
and status 1 with empty arrays when the coefficients, a layer, or a forcing jet is rejected. -/
def enclosuresWith (inv half : Array UInt64) (P : Array Float) (N m : UInt64) : Enclosed :=
  let cf := liftCoeffsWith inv half P N
  if cf.status == 0 then
    let n := 2 * m + 1
    let xs := meshPoints m
    let F := liftedField inv half P xs n
    if F.status == 0 then
      let G := fourierField inv half xs P cf.relo cf.rehi cf.imlo cf.imhi F.vlo F.vhi F.d1lo F.d1hi
        F.d2lo F.d2hi n
      if G.status == 0 then
        let H := affineLayer P 1128 4 8 G.vlo G.vhi G.d1lo G.d1hi G.d2lo G.d2hi n
        if H.status == 0 then
          let T := tanhLayer H.vlo H.vhi H.d1lo H.d1hi H.d2lo H.d2hi 8 n
          if T.status == 0 then
            let V := affineLayer P 1168 8 1 T.vlo T.vhi T.d1lo T.d1hi T.d2lo T.d2hi n
            if V.status == 0 then
              let A := LeanExe.build m fun j =>
                forcingJetWith inv half xs[(2 * j + 1).toNat]! xs[(2 * j + 2).toNat]!
              if LeanExe.loop m true fun j ok => ok && A[j.toNat]!.val.status == 0 then
                ⟨0, LeanExe.build m fun j => A[j.toNat]!.val.lo,
                  LeanExe.build m fun j => A[j.toNat]!.val.hi,
                  LeanExe.build m fun j => V.d2lo[(2 * j + 1).toNat]!,
                  LeanExe.build m fun j => V.d2hi[(2 * j + 1).toNat]!,
                  LeanExe.build (m + 1) fun i => V.vlo[(2 * i).toNat]!,
                  LeanExe.build (m + 1) fun i => V.vhi[(2 * i).toNat]!⟩
              else ⟨1, #[], #[], #[], #[], #[], #[]⟩
            else ⟨1, #[], #[], #[], #[], #[], #[]⟩
          else ⟨1, #[], #[], #[], #[], #[], #[]⟩
        else ⟨1, #[], #[], #[], #[], #[], #[]⟩
      else ⟨1, #[], #[], #[], #[], #[], #[]⟩
    else ⟨1, #[], #[], #[], #[], #[], #[]⟩
  else ⟨1, #[], #[], #[], #[], #[], #[]⟩

/-- The checker with the trigonometric tables as parameters: status 1 for invalid input, 3 when
`enclosuresWith` rejects a step, and otherwise the report of `poissonCompare` on the enclosures and
the proposals. -/
def learnedPoissonWith (inv half : Array UInt64) (P lo up : Array Float) (N : UInt64) : Report :=
  if shapeOk P lo up N then
    if entriesOk P lo up then
      let d := enclosuresWith inv half P N (lo.size.toUInt64 - 1)
      if d.status == 0 then poissonCompare d.aLo d.aHi d.dLo d.dHi d.vLo d.vHi lo up
      else ⟨3, 0, 0.0, 0.0, 0.0⟩
    else ⟨1, 0, 0.0, 0.0, 0.0⟩
  else ⟨1, 0, 0.0, 0.0, 0.0⟩

/-- The checker with the library's tables. -/
def learnedPoisson (P lo up : Array Float) (N : UInt64) : Report :=
  learnedPoissonWith Library.Numerics.Float64.Trig.invPi Library.Numerics.Float64.Trig.halfPi P lo
    up N

end Library.Numerics.Poisson.Learned
