module

public import Library.Numerics.Fourier.Layer.Example
import all Init.Data.Nat.Fold
import all Init.Data.BitVec.BasicAux
import all Init.Data.SInt.Float

@[expose] public section

/-!
One accepted case of the one-mode example, by the kernel's evaluation of the programs.  On the mesh
`{0, 1/2, 1}` of `[0, 1]`, `trigJets` accepts the coefficient boxes of `sin(2πx)` and
`fourierLayer` accepts their jets with `w = 1/2`, `b = 0`, `R_0 = 1`, and `R_(±1) = 1/2`, so
`oneMode_sound` gives jets that enclose `tanh(sin(2πx))` with its first two derivatives on both
cells.  The evaluation needs the bodies of `Nat.fold`, which `LeanExe.loop` unfolds to, and of the
conversions of core's `Float.toUInt64` and `Int64.toFloat`, which these `import all` lines make
visible in a module file.
-/

namespace Library.Numerics.Fourier.Layer

open CodeLib.IEEE64 (value Finite)
open Library.Numerics.Interval Library.Numerics.Interval.Jets
open Library.Numerics.Fourier.Spectral
open Library.Numerics.Integration (node)

/-- The mesh `{0, 1/2, 1}` of `[0, 1]`. -/
def halfMesh : Array Float := #[0.0, 0.5, 1.0]

theorem halfMesh_trig_accepted : (trigJets halfMesh 1.0 sinRe sinRe sinIm sinIm).status = 0 := by
  decide +kernel

theorem halfMesh_layer_accepted :
    let q := trigJets halfMesh 1.0 sinRe sinRe sinIm sinIm
    (fourierLayer halfMesh q.vlo q.vhi q.d1lo q.d1hi q.d2lo q.d2hi 1.0 0.5 0.0 #[0.5, 1.0, 0.5]
      #[0.0, 0.0, 0.0]).status = 0 := by
  decide +kernel

theorem halfMesh_layer_eq :
    (fun x => Real.tanh ((value (0.5 : Float).toBits + 1 / 2) * Real.sin (2 * Real.pi * x) +
      value (0.0 : Float).toBits)) = fun x => Real.tanh (Real.sin (2 * Real.pi * x)) := by
  funext x
  rw [half_value.2, zero_lit_value.2]
  ring_nf

/-- **The accepted example.**  On the two cells of `halfMesh`, the output jets enclose
`y(x) = tanh(sin(2πx))`, the layer for `z = sin(2πx)`, `w = 1/2`, `b = 0`, `R_0 = 1`, and
`R_(±1) = 1/2`, with its first two derivatives. -/
theorem halfMesh_example :
    let q := trigJets halfMesh 1.0 sinRe sinRe sinIm sinIm
    let r := fourierLayer halfMesh q.vlo q.vhi q.d1lo q.d1hi q.d2lo q.d2hi 1.0 0.5 0.0
      #[0.5, 1.0, 0.5] #[0.0, 0.0, 0.0]
    ∀ i < 2, JetOn (cellAt r.vlo r.vhi r.d1lo r.d1hi r.d2lo r.d2hi i) (node halfMesh i)
      (node halfMesh (i + 1)) fun x => Real.tanh (Real.sin (2 * Real.pi * x)) := by
  intro q r i hi
  have h := (oneMode_sound halfMesh 0.5 0.0 (by decide) halfMesh_trig_accepted
    halfMesh_layer_accepted).1 i hi
  rw [halfMesh_layer_eq] at h
  exact h

end Library.Numerics.Fourier.Layer
