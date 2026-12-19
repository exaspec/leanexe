module

public import Library.Numerics.Fourier.Fno.Example
public import Library.Numerics.Fourier.Layer.Accepted
import all Init.Data.Nat.Fold
import all Init.Data.BitVec.BasicAux
import all Init.Data.SInt.Float

@[expose] public section

/-!
The fixed input `sin(2πx)` through `net1`, by the kernel's evaluation of the programs.  On the mesh
`{0, 1/2, 1}` of `[0, 1]`, `trigJets` accepts the coefficient boxes of `sin(2πx)` (the Fourier
layer's `halfMesh_trig_accepted`) and `fno` accepts their jets with `net1`, so `sinInput_sound`
gives output jets that enclose `net1`'s exact model applied to `sin(2πx)` with its first two
derivatives on both cells.  The kernel's evaluation of `fno` takes about a minute and up to 14 GB,
beyond the default budget of heartbeats.
-/

namespace Library.Numerics.Fourier.Fno

open Library.Numerics.Fourier.Layer (trigJets sinRe sinIm halfMesh halfMesh_trig_accepted)

set_option maxHeartbeats 4000000 in
theorem sinNet1_accepted :
    let q := trigJets halfMesh 1.0 sinRe sinRe sinIm sinIm
    (fno halfMesh 1.0 q.vlo q.vhi q.d1lo q.d1hi q.d2lo q.d2hi net1Kinds net1Widths net1Modes
      net1Params).status = 0 := by
  decide +kernel

/-- **The accepted example with the fixed input.**  On the two cells of `{0, 1/2, 1}`, `fno`
accepts the jets of `sin(2πx)` with `net1`, and its output jets enclose the network's exact model
applied to `sin(2πx)` with its first two derivatives.  The proof is a term because the same term
after `intro q r` took the kernel about 95 s to check, as long as the evaluation of `fno`. -/
theorem sinNet1_example :
    let q := trigJets halfMesh 1.0 sinRe sinRe sinIm sinIm
    let r := fno halfMesh 1.0 q.vlo q.vhi q.d1lo q.d1hi q.d2lo q.d2hi net1Kinds net1Widths
      net1Modes net1Params
    r.status = 0 ∧
    FieldJets halfMesh 2 1 r.vlo r.vhi r.d1lo r.d1hi r.d2lo r.d2hi
      (netMap net1Params net1Kinds net1Widths net1Modes 1 (fun _ x => Real.sin (2 * Real.pi * x))
        4) :=
  ⟨sinNet1_accepted, (sinInput_sound halfMesh net1Kinds net1Widths net1Modes net1Params (by decide)
    (by decide) (by decide) (by decide) (by decide) halfMesh_trig_accepted sinNet1_accepted).1⟩

end Library.Numerics.Fourier.Fno
