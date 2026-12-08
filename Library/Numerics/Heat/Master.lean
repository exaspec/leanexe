module

public import Library.Numerics.Heat.Compiled
public import Library.Numerics.Heat.Proof
public import Verified.Master

@[expose] public section

/-!
The master theorem of the heat checker: the export `heatCheck` of `compiled.module`, called from a
ready store on any arguments, returns without a trap and without allocating a result that meets
`Certifies`, which the specification states without the program's functions.
-/

namespace Library.Numerics.Heat

theorem heatCheck_export :
    ({ name := "heatCheck", funcIdx := 43 } : Wasm.Export) ∈ compiled.module.exports := by
  decide +kernel

/-- The export allocates nothing. -/
theorem heatCheck_bound (x : Float × Float × Float × Float × UInt64 × UInt64 × UInt64 × UInt64 ×
    Array Float × Array Float × Array Float) : compiled.heatCheck.bound x = 0 := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _⟩ := x
  exact compiled.heatCheck.bound_eq _ _ _ _ _ _ _ _ _ _ _

/-- The export `heatCheck`, called on `κ`, `L`, `T`, `tol`, `m`, `n`, `nx`, `nt`, and the arrays
`v`, `f`, `g`, returns a result `r` that meets `Certifies`: the status is 0, 1, 2, or 3; it is 1
exactly when the input is not `Valid`; on 0 and 2 the residual bound `r.resid`, the bottom bound
`r.init`, the side bound `r.side`, and the solution-error bound `r.bound` are finite and satisfy
`Bounds`, so that `|v - u| ≤ r.bound` on `[0, L] × [0, T]` for every classical solution `u` of
`u_t - κ u_xx = f` with `u = g` on the parabolic boundary; on 0 `r.bound ≤ tol`, and on 2
`tol < r.bound`.  The call allocates nothing: the bound of the store's room is 0. -/
theorem heatCheck_master :
    Verified.Master compiled.module compiled.tables "heatCheck" (fun _ => 0)
      (fun _ : Float × Float × Float × Float × UInt64 × UInt64 × UInt64 × UInt64 × Array Float ×
        Array Float × Array Float => True)
      (fun x (r : Result) => Certifies x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2.1
        x.2.2.2.2.2.2.1 x.2.2.2.2.2.2.2.1 x.2.2.2.2.2.2.2.2.1 x.2.2.2.2.2.2.2.2.2.1
        x.2.2.2.2.2.2.2.2.2.2 r) :=
  .of_trapFree (.ofA compiled.heatCheck.trapFree) nofun heatCheck_export
    (fun _ _ _ _ _ => trivial) (fun x _ _ _ _ h => by rwa [heatCheck_bound] at h)
    fun _ _ _ x ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
      _, _, _, _, _, _, _, _, ⟨_, _, hv⟩, _, _, _, ⟨_, _, hf⟩, _, _, hg⟩ _ => by
      have sv := hv.values.size_lt_memory32
      have sf := hf.values.size_lt_memory32
      have sg := hg.values.size_lt_memory32
      simp only [Array.size_map] at sv sf sg
      exact heatCheck_sound _ _ _ _ _ _ _ _ _ _ _ (by omega) (by omega) (by omega)

#print axioms heatCheck_master

end Library.Numerics.Heat
