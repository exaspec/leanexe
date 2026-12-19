module

public import Library.Numerics.Fourier.Fno.Compiled
public import Library.Numerics.Fourier.Fno.Accept
public import Verified.Master

@[expose] public section

/-!
The master theorems of the network's module: the export `fno` of `compiled.module`, called from a
ready store with room for its allocation bound on any arguments, returns without a trap a result
that `FnoSpec` describes, and the export `trigJets`, the Fourier layer's input jets of a
trigonometric series, one that `TrigJetsSpec` describes.  An array in the module's memory has fewer
than `2^29` elements, which gives the size premises of `fno_spec` and `trigJets_spec`.
-/

namespace Library.Numerics.Fourier.Fno

open LeanExe.Pipeline
open Library.Numerics.Fourier.Layer (TrigJetsSpec trigJets_spec)

theorem fno_export :
    ({ name := "fno", funcIdx := 111 } : Wasm.Export) ∈ compiled.module.exports := by
  decide +kernel

theorem trigJets_export :
    ({ name := "trigJets", funcIdx := 112 } : Wasm.Export) ∈ compiled.module.exports := by
  decide +kernel

theorem size_of_borrowed {heap : Heap} {store : Wasm.Store Unit} {vs : List Wasm.Value}
    {xs : Array Float} (h : Represent.borrowed heap store vs xs) : xs.size < 2 ^ 29 := by
  obtain ⟨_, _, hxs⟩ := h
  have := hxs.values.size_lt_memory32
  simp only [Array.size_map] at this
  omega

theorem size_of_borrowed_words {heap : Heap} {store : Wasm.Store Unit} {vs : List Wasm.Value}
    {xs : Array UInt64} (h : Represent.borrowed heap store vs xs) : xs.size < 2 ^ 29 := by
  obtain ⟨_, _, hxs⟩ := h
  have := hxs.values.size_lt_memory32
  omega

/-- The export `fno`, called on a mesh `xs` of `[0, L]`, the period `L`, the six arrays of the
input field's jets, the layers' kinds, widths, and modes, and the parameters, from a store with
room for `compiled.fno.bound`, returns without a trap a vector of jets that `FnoSpec` describes:
status 0, 1, or 3, and 3 exactly for invalid input, which includes every network with an
unsupported layer; an accepted result comes from valid input, holds valid jets of the last layer's
channels, and for every family whose channels the input jets enclose on every cell, the output
jets enclose every channel of the network's exact continuum model applied to it, with its first
two derivatives, on every cell; valid input within the stated limits `FnoLimits` is accepted, with
output jets within the budget after the last layer.  `pointwise_of_sound` and `fno_robust` apply
to the result through `FnoSound`. -/
theorem fno_master :
    Verified.Master compiled.module compiled.tables "fno" compiled.fno.bound
      (fun _ : Array Float × Float × Array Float × Array Float × Array Float × Array Float ×
        Array Float × Array Float × Array UInt64 × Array UInt64 × Array UInt64 × Array Float =>
        True)
      (fun p r => FnoSpec p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2.1 p.2.2.2.2.2.2.1
        p.2.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2.2.2.2.1
        p.2.2.2.2.2.2.2.2.2.2.2 r) :=
  .of_trapFree compiled.fno.trapFree (Verified.tables_at [0, 1] (by decide) rfl)
    fno_export (fun _ _ _ _ h => h) (fun _ _ _ _ _ h => h)
    fun _ _ _ _ ⟨_, _, _, h0, _, _, _, _, _, _, _, h1, _, _, _, h2, _, _, _, h3, _, _, _, h4, _, _,
      _, h5, _, _, _, h6, _, _, _, hk, _, _, _, hw, _, _, _, hm, hP⟩ _ =>
      fno_spec _ _ _ _ _ _ _ _ _ _ _ _ (size_of_borrowed h0) (size_of_borrowed_words hk)
        (size_of_borrowed_words hw) (size_of_borrowed_words hm) (size_of_borrowed hP)
        (size_of_borrowed h1) (size_of_borrowed h2) (size_of_borrowed h3) (size_of_borrowed h4)
        (size_of_borrowed h5) (size_of_borrowed h6)

/-- The export `trigJets` of this module, the Fourier layer's input jets of a trigonometric series,
returns without a trap a vector of jets that `TrigJetsSpec` describes. -/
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

#print axioms fno_master
#print axioms fno_spec
#print axioms fno_accepts
#print axioms fno_ibp_sound
#print axioms trigJets_master

end Library.Numerics.Fourier.Fno
