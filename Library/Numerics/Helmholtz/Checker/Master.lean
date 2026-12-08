module

public import Library.Numerics.Helmholtz.Checker.Compiled
public import Library.Numerics.Helmholtz.Checker.Proof
public import Verified.Master

@[expose] public section

/-!
The master theorem of the Helmholtz checker: the export `helmholtzCheck` of `compiled.module`, a
wrapper that passes the sine tables to `helmholtzCheckWith`, called from a ready store on any
arguments, returns without a trap a report that `CheckSpecH` describes.  An array argument in
memory has fewer than `2^29` elements, which gives the bounds `2^52` and `2^63` that
`helmholtzCheck_sound` takes.
-/

namespace Library.Numerics.Helmholtz.Checker

open LeanExe.Pipeline

theorem size_of_borrowedH {heap : Heap} {store : Wasm.Store Unit} {vs : List Wasm.Value}
    {xs : Array Float} (h : Represent.borrowed heap store vs xs) : xs.size < 2 ^ 29 := by
  obtain ⟨_, _, hxs⟩ := h
  have := hxs.values.size_lt_memory32
  simp only [Array.size_map] at this
  omega

theorem helmholtzCheck_export :
    ({ name := "helmholtzCheck", funcIdx := 60 } : Wasm.Export) ∈ compiled.module.exports := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- The export `helmholtzCheck`, called on the coefficients `a` of the forcing and `v` of the
candidate, the mesh `x`, the wave number `κ`, the period `L`, and the tolerance, from a ready store
that holds the sine tables and has room for its allocation bound, returns without a trap a report
`(status, bound, ε, δ₀, δ₁, g)` that `CheckSpecH` describes: status 1 exactly for invalid input;
with status 0 or 2, `sin(κ L / 2) ≠ 0`, finite words, `|-v'' - κ² v - a| ≤ ε` at every point of
`[0, L]`, `|v(0) - v(L)| ≤ δ₀`, `|v'(0) - v'(L)| ≤ δ₁`, a gain `g ≥ 1 / (2 |sin(κ L / 2)|)`, a
bound at least `g ((L ε + δ₁) / κ + δ₀)`, and a solution of the periodic problem, unique on
`[0, L]`, within the bound of `v` at every point of `[0, L]`; status 0 for a bound at most the
tolerance and 2 for a bound above it; and no status other than 0 to 4.  No theorem states when
status 3 or 4 occurs: they imply only that the input is valid.  No theorem bounds `ε`, `δ₀`,
`δ₁`, the gain, or the bound from above. -/
theorem helmholtzCheck_master :
    Verified.Master compiled.module compiled.tables "helmholtzCheck"
      compiled.helmholtzCheck.bound
      (fun _ : Array Float × Array Float × Array Float × Float × Float × Float => True)
      (fun p r => CheckSpecH p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2 r) :=
  .of_trapFree compiled.helmholtzCheck.trapFree (Verified.tables_at [0, 1] (by decide) rfl)
    helmholtzCheck_export (fun _ _ _ _ h => h) (fun _ _ _ _ _ h => h)
    fun _ _ _ _ ⟨_, _, _, ha, _, _, _, hv, _, _, _, hx, _⟩ _ =>
      helmholtzCheck_sound (by have := size_of_borrowedH ha; omega)
        (by have := size_of_borrowedH hv; omega) (by have := size_of_borrowedH hx; omega)

#print axioms helmholtzCheck_master

end Library.Numerics.Helmholtz.Checker
