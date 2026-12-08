module

public import Library.Numerics.Burgers.Compiled
public import Library.Numerics.Burgers.Proof
public import Verified.Master

@[expose] public section

/-!
The master theorem of the Burgers checker: the export `burgersCheck` of `compiled.module`, a
wrapper that passes the tables of `sin`, `cos`, and `exp` to `burgersCheckWith`, called from a
ready store on any arguments, returns without a trap a result that meets `Certifies`.
-/

namespace Library.Numerics.Burgers

theorem burgersCheck_export :
    ({ name := "burgersCheck", funcIdx := 76 } : Wasm.Export) ∈ compiled.module.exports := by
  decide +kernel

/-- The call allocates nothing: the generated bound of the wrapper's room is 0. -/
theorem burgersCheck_bound (x : Float × Float × Float × Float × UInt64 × UInt64 × UInt64 × UInt64 ×
    Array Float × Array Float × Array Float) : compiled.burgersCheck.bound x = 0 := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _⟩ := x
  exact compiled.burgersCheck.bound_eq _ _ _ _ _ _ _ _ _ _ _

/-- The export `burgersCheck`, called on `ν`, `L`, `T`, `tol`, `K`, `n`, `nx`, `nt`, and the arrays
`v`, `f`, `u0`, returns a result `r` that meets `Certifies`: the status is 0, 1, 2, or 3; it is 1
exactly when the input is not `Valid`; on 0 and 2 the residual bound `r.resid`, the initial bound
`r.init`, the slope bound `r.growth`, and the error bound `r.bound` are finite and satisfy
`Bounds`, so that `(∫₀ᴸ (v - u)²)^(1/2) ≤ r.bound` at every time of `[0, T]` for every classical
solution `u` of `u_t + u u_x - ν u_xx = f` with period `L` and `u(x, 0) = u0(x)`; on 0
`r.bound ≤ tol`, and on 2 `tol < r.bound`.  The call allocates nothing: the bound of the store's
room is 0. -/
theorem burgersCheck_master :
    Verified.Master compiled.module compiled.tables "burgersCheck" (fun _ => 0)
      (fun _ : Float × Float × Float × Float × UInt64 × UInt64 × UInt64 × UInt64 × Array Float ×
        Array Float × Array Float => True)
      (fun x (r : Result) => Certifies x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2.1
        x.2.2.2.2.2.2.1 x.2.2.2.2.2.2.2.1 x.2.2.2.2.2.2.2.2.1 x.2.2.2.2.2.2.2.2.2.1
        x.2.2.2.2.2.2.2.2.2.2 r) :=
  .of_trapFree compiled.burgersCheck.trapFree (Verified.tables_at [0, 1, 2] (by decide) rfl)
    burgersCheck_export (fun _ _ _ _ _ => trivial)
    (fun x _ _ _ _ h => by rwa [burgersCheck_bound] at h)
    fun _ _ _ x ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
      _, _, _, _, _, _, _, _, ⟨_, _, hv⟩, _, _, _, ⟨_, _, hf⟩, _, _, hu⟩ _ => by
      have sv := hv.values.size_lt_memory32
      have sf := hf.values.size_lt_memory32
      have su := hu.values.size_lt_memory32
      simp only [Array.size_map] at sv sf su
      exact burgersCheck_sound _ _ _ _ _ _ _ _ _ _ _ (by omega) (by omega) (by omega)

#print axioms burgersCheck_master

end Library.Numerics.Burgers
