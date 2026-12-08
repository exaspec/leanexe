module

public import Library.Numerics.Poisson.Checker.Compiled
public import Library.Numerics.Poisson.Checker.Proof
public import Verified.Master

@[expose] public section

/-!
The master theorem of the checker: the export `poissonCheck` of `compiled.module`, called from a
ready store with room for its allocation bound on any arguments, returns without a trap a report
that `CheckSpec` describes.  An array argument in memory has fewer than `2^29` elements, which gives
the bounds `2^52` and `2^63` on the sizes that `poissonCheck_sound` takes.
-/

namespace Library.Numerics.Poisson.Checker

open LeanExe.Pipeline

theorem size_of_borrowed {heap : Heap} {store : Wasm.Store Unit} {vs : List Wasm.Value}
    {xs : Array Float} (h : Represent.borrowed heap store vs xs) : xs.size < 2 ^ 52 := by
  obtain ⟨_, _, hxs⟩ := h
  have := hxs.values.size_lt_memory32
  simp only [Array.size_map] at this
  omega

theorem poissonCheck_export :
    ({ name := "poissonCheck", funcIdx := 39 } : Wasm.Export) ∈ compiled.module.exports := by
  decide +kernel

/-- The export `poissonCheck`, called on the forcing's coefficients `a`, the candidate's
coefficients `v`, the mesh `x`, the length `L`, the boundary values `g₀` and `g₁`, and the
tolerance, returns a report `(status, bound, ε, δ)` that `CheckSpec` describes: status 1 exactly
for invalid input; with status 0 or 2, finite words with `|-v''(t) - a(t)| ≤ ε` at every `t` of
`[0, L]`, boundary errors at most `δ`, a bound at least `δ + L² ε / 8` and at most
`(1 + 2^-48) (δ + L² ε / 8) + (1 + L + L²) 2^-1070`, and a solution of `-u'' = a` on `(0, L)`
with `u(0) = g₀` and `u(L) = g₁`, unique on `[0, L]`, from which the candidate differs by at most
the bound at every point of `[0, L]`; status 0 for a bound at most the tolerance and 2 for a bound
above it; status 0 or 2 for valid input with `ModerateInput`, so that status 3 arises only outside
those magnitudes, with `ε` at most `residualCeiling a v L` and `δ` at most `boundaryCeiling v L g₀ g₁`,
a priori magnitudes of the coefficients, `L`, and the boundary values that allow words far above
the true residual and boundary errors; and no status other than 0 to 3. -/
theorem poissonCheck_master :
    Verified.Master compiled.module compiled.tables "poissonCheck" compiled.poissonCheck.bound
      (fun _ : Array Float × Array Float × Array Float × Float × Float × Float × Float => True)
      (fun p r =>
        CheckSpec p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2.1 p.2.2.2.2.2.2 r) :=
  .of_trapFree (.ofA compiled.poissonCheck.trapFree) nofun poissonCheck_export
    (fun _ _ _ _ h => h) (fun _ _ _ _ _ h => h)
    fun _ _ _ _ ⟨_, _, _, h1, _, _, _, h2, _, _, _, h3, _⟩ _ =>
      poissonCheck_sound (size_of_borrowed h1) (size_of_borrowed h2)
        (by have := size_of_borrowed h3; omega)

#print axioms poissonCheck_master

end Library.Numerics.Poisson.Checker
