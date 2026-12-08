module

public import Library.Numerics.Poisson.Network.Compiled
public import Library.Numerics.Poisson.Network.Accept
public import Verified.Master

@[expose] public section

/-!
The master theorem of the network checker: the export `poissonNetCheck` of `compiled.module`,
called from a ready store with room for its allocation bound on any arguments, returns without a
trap a report that `CheckSpecNet` describes.  An array argument in memory has fewer than `2^29`
elements, which gives the bound `2^63` on the sizes that `poissonNetCheck_sound` takes.
-/

namespace Library.Numerics.Poisson.Network

open LeanExe.Pipeline

theorem size_of_borrowed {heap : Heap} {store : Wasm.Store Unit} {vs : List Wasm.Value}
    {xs : Array Float} (h : Represent.borrowed heap store vs xs) : xs.size < 2 ^ 29 := by
  obtain ⟨_, _, hxs⟩ := h
  have := hxs.values.size_lt_memory32
  simp only [Array.size_map] at this
  omega

theorem poissonNetCheck_export :
    ({ name := "poissonNetCheck", funcIdx := 57 } : Wasm.Export) ∈ compiled.module.exports := by
  decide +kernel

/-- The export `poissonNetCheck`, called on the forcing's coefficients `a`, the network's parameters
`c`, `w`, and `b`, the mesh `x`, the network's constant `d`, the length `L`, the boundary values
`g₀` and `g₁`, and the tolerance, returns a report `(status, bound, ε, δ)` that `CheckSpecNet`
describes: status 1 exactly for invalid input; with status 0 or 2, finite words with
`|-v''(t) - a(t)| ≤ ε` at every `t` of `[0, L]` for the network `v(t) = d + Σⱼ cⱼ tanh(wⱼ t + bⱼ)`,
boundary errors at most `δ`, a bound at least `δ + L² ε / 8` and at most
`(1 + 2^-48) (δ + L² ε / 8) + (1 + L + L²) 2^-1070`, and a solution of `-u'' = a` on `(0, L)` with
`u(0) = g₀` and `u(L) = g₁`, unique on `[0, L]`, from which the network differs by at most the
bound at every point of `[0, L]`; status 0 for a bound at most the tolerance and 2 for a bound
above it; status 0 or 2 for valid input with `ModerateNet`, so that status 3 arises only outside
those magnitudes, with `ε` at most `residualCeilingNet` and `δ` at most `boundaryCeilingNet`, a
priori magnitudes of the parameters, the forcing, `L`, and the boundary values that allow words far
above the true residual and boundary errors; and no status other than 0 to 3. -/
theorem poissonNetCheck_master :
    Verified.Master compiled.module compiled.tables "poissonNetCheck" compiled.poissonNetCheck.bound
      (fun _ : Array Float × Array Float × Array Float × Array Float × Array Float × Float ×
        Float × Float × Float × Float => True)
      (fun p r => CheckSpecNet p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2.1
        p.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2.2.2 r) :=
  .of_trapFree (.ofA compiled.poissonNetCheck.trapFree) nofun poissonNetCheck_export
    (fun _ _ _ _ _ => trivial) (fun _ _ _ _ _ h => h)
    fun _ _ _ _ ⟨_, _, _, ha, _, _, _, hc, _, _, _, hw, _, _, _, hb, _, _, _, hx, _⟩ _ =>
      poissonNetCheck_sound (by have := size_of_borrowed ha; omega)
        (by have := size_of_borrowed hc; omega) (by have := size_of_borrowed hw; omega)
        (by have := size_of_borrowed hb; omega) (by have := size_of_borrowed hx; omega)

#print axioms poissonNetCheck_master

end Library.Numerics.Poisson.Network
