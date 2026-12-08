module

public import Library.Numerics.Fourier.Spectral.Compiled
public import Library.Numerics.Fourier.Spectral.Proof
public import Verified.Master

@[expose] public section

/-!
The master theorem of the spectral sum: the export `spectralJet` of `compiled.module`, called from
a ready store on any arguments, returns without a trap a result that `SpectralJetSpec` describes.
An array in the module's memory has fewer than `2^29` elements, which gives the size premises of
`spectralJet_spec`, and the call allocates nothing (`compiled.spectralJet.bound_eq`).
-/

namespace Library.Numerics.Fourier.Spectral

open LeanExe.Pipeline

theorem spectralJet_export :
    ({ name := "spectralJet", funcIdx := 49 } : Wasm.Export) ∈ compiled.module.exports := by
  decide +kernel

theorem size_of_borrowed {heap : Heap} {store : Wasm.Store Unit} {vs : List Wasm.Value}
    {xs : Array Float} (h : Represent.borrowed heap store vs xs) : xs.size < 2 ^ 29 := by
  obtain ⟨_, _, hxs⟩ := h
  have := hxs.values.size_lt_memory32
  simp only [Array.size_map] at this
  omega

/-- The export `spectralJet`, called on a period `L`, a cell `[a, b]`, the parts `rre` and `rim` of
the multipliers, and the coefficient intervals `[zrl, zrh]` and `[zil, zih]`, returns without a
trap two jets that `SpectralJetSpec` describes: status 3 in every interval exactly for invalid
input, status 0 or 1 otherwise; for every `ζ` in the coefficient intervals and every real point `x`
of the cell, the intervals `val`, `d1`, and `d2` of the real jet, when accepted, contain the real
parts of `S_m(x) = Σ_{|k| ≤ K} R_k ζ_k (2πik/L)^m e^(2πikx/L)` for `m = 0, 1, 2`, respectively, and
those of the imaginary jet the imaginary parts, `K = n / 2` for arrays of `n` floats; and the real
jet, when accepted, encloses `Re S_0` on the cell, and the imaginary jet `Im S_0`.  The statement does not
state acceptance: the generated `compiled.spectralJet.implements` identifies the export with the
Lean function `spectralJet`, of which `cosExample_accepted` proves one accepted case. -/
theorem spectralJet_master :
    Verified.Master compiled.module compiled.tables "spectralJet" compiled.spectralJet.bound
      (fun _ : Float × Float × Float × Array Float × Array Float × Array Float × Array Float ×
        Array Float × Array Float => True)
      (fun p r => SpectralJetSpec p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2.1
        p.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2.2 r) :=
  .of_trapFree compiled.spectralJet.trapFree (Verified.tables_at [0, 1] (by decide) rfl)
    spectralJet_export (fun _ _ _ _ _ => trivial) (fun _ _ _ _ _ h => h)
    fun _ _ _ _ ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h1, _, _, _, h2, _, _, _, h3, _, _,
      _, h4, _, _, _, h5, h6⟩ _ =>
      spectralJet_spec _ _ _ _ _ _ _ _ _ (by have := size_of_borrowed h1; omega)
        (by have := size_of_borrowed h2; omega) (by have := size_of_borrowed h3; omega)
        (by have := size_of_borrowed h4; omega) (by have := size_of_borrowed h5; omega)
        (by have := size_of_borrowed h6; omega)

#print axioms spectralJet_master
#print axioms spectralJet_sound
#print axioms spectralJet_spec

end Library.Numerics.Fourier.Spectral
