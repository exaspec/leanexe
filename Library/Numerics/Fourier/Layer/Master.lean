module

public import Library.Numerics.Fourier.Layer.Compiled
public import Library.Numerics.Fourier.Layer.Input
public import Verified.Master

@[expose] public section

/-!
The master theorem of the layer: the export `fourierLayer` of `compiled.module`, called from a
ready store with room for its allocation bound on any arguments, returns without a trap a result
that `FourierLayerSpec` describes.  An array in the module's memory has fewer than `2^29` elements,
which gives the size premises of `fourierLayer_spec`.
-/

namespace Library.Numerics.Fourier.Layer

open LeanExe.Pipeline

theorem fourierLayer_export :
    ({ name := "fourierLayer", funcIdx := 105 } : Wasm.Export) ∈ compiled.module.exports := by
  decide +kernel

theorem size_of_borrowed {heap : Heap} {store : Wasm.Store Unit} {vs : List Wasm.Value}
    {xs : Array Float} (h : Represent.borrowed heap store vs xs) : xs.size < 2 ^ 29 := by
  obtain ⟨_, _, hxs⟩ := h
  have := hxs.values.size_lt_memory32
  simp only [Array.size_map] at this
  omega

/-- The export `fourierLayer`, called on a mesh `xs` of `[0, L]`, the six arrays of the input
jets of one cell each, the period `L`, the weight `w`, the bias `b`, and the multipliers `rre` and
`rim`, from a store with room for `compiled.fourierLayer.bound`, returns without a trap a vector
of jets that `FourierLayerSpec` describes: status 0, 1, or 3, and 3 exactly for invalid input; the
result is accepted exactly when the input is valid and every intermediate result is accepted, the
Fourier coefficients and each cell's jets of the local map, of the spectral sum, of their sum,
and of tanh; an accepted result holds valid jets, and for every `z` that the input jets enclose with
its first two derivatives on every cell, each output jet encloses the layer
`y = tanh(w z + b + Re S(z))` with its first two derivatives on its cell, and at every real point
of `[0, L]` some cell's intervals contain `y(x)`, `y'(x)`, and `y''(x)`.  No clause bounds the
inputs on which the intermediate results are accepted; `halfMesh_layer_accepted` proves one such
input. -/
theorem fourierLayer_master :
    Verified.Master compiled.module compiled.tables "fourierLayer" compiled.fourierLayer.bound
      (fun _ : Array Float × Array Float × Array Float × Array Float × Array Float × Array Float ×
        Array Float × Float × Float × Float × Array Float × Array Float => True)
      (fun p r => FourierLayerSpec p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2.1
        p.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2.2.2.1
        p.2.2.2.2.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2.2.2.2.2 r) :=
  .of_trapFree compiled.fourierLayer.trapFree (Verified.tables_at [0, 1] (by decide) rfl)
    fourierLayer_export (fun _ _ _ _ h => h) (fun _ _ _ _ _ h => h)
    fun _ _ _ _ ⟨_, _, _, h0, _, _, _, h1, _, _, _, h2, _, _, _, h3, _, _, _, h4, _, _, _, h5,
      _, _, _, h6, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h7, h8⟩ _ =>
      fourierLayer_spec _ _ _ _ _ _ _ _ _ _ _ _ (size_of_borrowed h0) (size_of_borrowed h1)
        (size_of_borrowed h2) (size_of_borrowed h3) (size_of_borrowed h4) (size_of_borrowed h5)
        (size_of_borrowed h6) (size_of_borrowed h7) (size_of_borrowed h8)

theorem trigJets_export :
    ({ name := "trigJets", funcIdx := 106 } : Wasm.Export) ∈ compiled.module.exports := by
  decide +kernel

/-- The export `trigJets`, called on a mesh `xs`, a period `L`, and coefficient boxes
`[crl, crh] + i [cil, cih]`, from a store with room for `compiled.trigJets.bound`, returns without a
trap a vector of jets that `TrigJetsSpec` describes: status 3 exactly for invalid input
(`ValidTrig`), 0 or 1 otherwise, and 0 exactly when the input is valid and every cell's jet of the
spectral sum is accepted (`TrigCells`); an accepted result holds one jet per cell, and for every
coefficient vector in the boxes each cell's jet encloses the series `Re Σ_k ζ_k e^(2πikx/L)` with
its first two derivatives on the cell, so that the jets meet the layer's input certificate. -/
theorem trigJets_master :
    Verified.Master compiled.module compiled.tables "trigJets" compiled.trigJets.bound
      (fun _ : Array Float × Float × Array Float × Array Float × Array Float × Array Float => True)
      (fun p r => TrigJetsSpec p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2 r) :=
  .of_trapFree compiled.trigJets.trapFree (Verified.tables_at [0, 1] (by decide) rfl)
    trigJets_export (fun _ _ _ _ h => h) (fun _ _ _ _ _ h => h)
    fun _ _ _ _ ⟨_, _, _, h0, _, _, _, _, _, _, _, h1, _, _, _, h2, _, _, _, h3, h4⟩ _ =>
      trigJets_spec _ _ _ _ _ _ (by have := size_of_borrowed h0; omega)
        (by have := size_of_borrowed h1; omega) (by have := size_of_borrowed h2; omega)
        (by have := size_of_borrowed h3; omega) (by have := size_of_borrowed h4; omega)

#print axioms fourierLayer_master
#print axioms fourierLayer_sound
#print axioms trigJets_master
#print axioms trigLayer_sound

end Library.Numerics.Fourier.Layer
