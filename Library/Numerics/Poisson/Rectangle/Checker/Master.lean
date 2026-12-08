module

public import Library.Numerics.Poisson.Rectangle.Checker.Compiled
public import Library.Numerics.Poisson.Rectangle.Checker.Proof
public import Verified.Master

@[expose] public section

/-!
The master theorem of the two-dimensional checker: the export `poissonCheck2` of
`compiled.module`, called from a ready store with room for its allocation bound on any arguments,
returns without a trap a report that `CheckSpec2` describes.  An array argument in memory has
fewer than `2^29` elements, which gives the bounds `2^63` on the coefficient arrays and `2^32` on
the meshes that `poissonCheck2_sound` takes.
-/

namespace Library.Numerics.Poisson.Rectangle.Checker

open LeanExe.Pipeline

theorem size_of_borrowed {heap : Heap} {store : Wasm.Store Unit} {vs : List Wasm.Value}
    {xs : Array Float} (h : Represent.borrowed heap store vs xs) : xs.size < 2 ^ 29 := by
  obtain ⟨_, _, hxs⟩ := h
  have := hxs.values.size_lt_memory32
  simp only [Array.size_map] at this
  omega

theorem poissonCheck2_export :
    ({ name := "poissonCheck2", funcIdx := 35 } : Wasm.Export) ∈ compiled.module.exports := by
  decide +kernel

/-- The export `poissonCheck2`, called on the coefficients `a` of the forcing, `v` of the candidate,
and `g` of the boundary data, each an array of `n²` words with the coefficient of `xⁱ yʲ` at index
`i n + j`, the meshes `x` and `y`, the side lengths `Lx` and `Ly`, and the tolerance, returns a
report `(status, bound, ε, δ)` that `CheckSpec2` describes: status 1 exactly for invalid input;
with status 0 or 2, finite words with `|-Δv - a| ≤ ε` at every point of `[0, Lx] × [0, Ly]`,
`|v - g| ≤ δ` at every boundary point, the corners included, a bound at least
`δ + min(Lx, Ly)² ε / 8` and at most `(1 + 2^-48)` times it plus `(1 + m + m²) 2^-1070` with
`m = min(Lx, Ly)`, and every solution of `-Δu = a` in the open rectangle with `u = g` on its
boundary within the bound of `v` at every point of the closed rectangle; status 0 for a bound at
most the tolerance and 2 for a bound above it; status 0 or 2 for valid input with
`ModerateInput2`, so that status 3 arises only outside those magnitudes, with `ε` at most
`residualMagnitude2` and `δ` at most `boundaryMagnitude2` at `max(1, Lx)` and `max(1, Ly)`, a priori
magnitudes of the coefficients and the side lengths that allow words far above the true residual
and boundary errors; and no status other than 0 to 3. -/
theorem poissonCheck2_master :
    Verified.Master compiled.module compiled.tables "poissonCheck2" compiled.poissonCheck2.bound
      (fun _ : Array Float × Array Float × Array Float × Array Float × Array Float × UInt64 ×
        Float × Float × Float => True)
      (fun p r => CheckSpec2 p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2.1
        p.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2.2 r) :=
  .of_trapFree (.ofA compiled.poissonCheck2.trapFree) nofun poissonCheck2_export
    (fun _ _ _ _ h => h) (fun _ _ _ _ _ h => h)
    fun _ _ _ _ ⟨_, _, _, ha, _, _, _, hv, _, _, _, hg, _, _, _, hx, _, _, _, hy, _⟩ _ =>
      poissonCheck2_sound (by have := size_of_borrowed ha; omega)
        (by have := size_of_borrowed hv; omega) (by have := size_of_borrowed hg; omega)
        (by have := size_of_borrowed hx; omega) (by have := size_of_borrowed hy; omega)

#print axioms poissonCheck2_master

end Library.Numerics.Poisson.Rectangle.Checker
