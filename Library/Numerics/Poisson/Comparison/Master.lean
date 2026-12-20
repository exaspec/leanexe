module

public import Library.Numerics.Poisson.Comparison.Compiled
public import Library.Numerics.Poisson.Comparison.Proof
public import Verified.Master

@[expose] public section

/-!
The master theorem of the comparison checker: the export `poissonCompare` of `compiled.module`,
called from a ready store on any eight arrays, returns without a trap a report that `CompareSpec`
describes.  An array argument in memory has fewer than `2^29` words, which gives the bound `2^64`
on the sizes that `poissonCompare_sound` takes.  The call allocates nothing: the generated bound
`compiled.poissonCompare.bound` is 0.  `poissonCompare_callSpec` states the call as an equation
with the Lean function, for a caller that applies the Lean function's theorems to the report.
-/

namespace Library.Numerics.Poisson.Comparison

open LeanExe.Pipeline

theorem size_of_borrowed {heap : Heap} {store : Wasm.Store Unit} {vs : List Wasm.Value}
    {xs : Array Float} (h : Represent.borrowed heap store vs xs) : xs.size < 2 ^ 29 := by
  obtain ⟨_, _, hxs⟩ := h
  have := hxs.values.size_lt_memory32
  simp only [Array.size_map] at this
  omega

theorem poissonCompare_export :
    ({ name := "poissonCompare", funcIdx := 36 } : Wasm.Export) ∈ compiled.module.exports := by
  decide +kernel

/-- The export `poissonCompare`, called on the enclosures `aLo` and `aHi` of the forcing and `dLo`
and `dHi` of the candidate's second derivative on the cells, the enclosures `vLo` and `vHi` of the
candidate at the nodes, and the proposals `lo` and `up`, returns without a trap a report
`(status, node, B, E, R)` that `CompareSpec` describes: status 1 exactly for invalid arrays, 4
exactly when the first failing interior test has accepted intervals, 3 exactly when it has a
rejected interval or a step of the words is rejected, and 0 or 2 otherwise; on status 0 or 2 the
words of the checked calculation, the comparison inequalities, `E* ≤ E`, `R* ≤ R`,
`E + R / (8 m²) ≤ B`, and, for every forcing and candidate that the arrays enclose, every solution
of `-u'' = a` on `(0, 1)` with zero boundary values between the proposals at the nodes and within
`B` of the candidate on `[0, 1]`; and `50 B ≤ 1` exactly on status 0 and `50 B > 1` on status 2. -/
theorem poissonCompare_master :
    Verified.Master compiled.module compiled.tables "poissonCompare" compiled.poissonCompare.bound
      (fun _ : Array Float × Array Float × Array Float × Array Float × Array Float ×
        Array Float × Array Float × Array Float => True)
      (fun p r => CompareSpec p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2.1
        p.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2 r) :=
  .of_trapFree (.ofA compiled.poissonCompare.trapFree) nofun poissonCompare_export
    (fun _ _ _ _ _ => trivial) (fun _ _ _ _ _ h => h)
    fun _ _ _ _ ⟨_, _, _, h1, _, _, _, h2, _, _, _, h3, _, _, _, h4, _, _, _, h5, _, _, _, h6,
      _, _, _, h7, h8⟩ _ =>
      poissonCompare_sound ⟨by have := size_of_borrowed h1; omega,
        by have := size_of_borrowed h2; omega, by have := size_of_borrowed h3; omega,
        by have := size_of_borrowed h4; omega, by have := size_of_borrowed h5; omega,
        by have := size_of_borrowed h6; omega, by have := size_of_borrowed h7; omega,
        by have := size_of_borrowed h8; omega⟩

/-- The call of function 36 of the module, which `poissonCompare_export` shows is the export
`poissonCompare`, from a ready store of the module on any eight borrowed arrays, with room for the
generated bound, which `compiled.poissonCompare.bound_eq` shows is 0: it returns the report
`poissonCompare aLo aHi dLo dHi vLo vHi lo up` of the Lean function without a trap, raises `top` by
at most the bound, keeps every borrowed array and every region of the heap, places the result
outside those regions, and leaves a ready store, so that `poissonCompare_certified` and
`poissonCompare_sound` apply to the report that a caller reads.  The theorem concerns calls on
`compiled.module`; a host that computes the arrays with another module places them in this
module's memory before the call. -/
theorem poissonCompare_callSpec :
    Verified.CallSpec compiled.module compiled.tables 36
      (fun x : Array Float × Array Float × Array Float × Array Float × Array Float ×
          Array Float × Array Float × Array Float =>
        poissonCompare x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2.1 x.2.2.2.2.2.2.1
          x.2.2.2.2.2.2.2)
      compiled.poissonCompare.bound :=
  (Verified.ImplementsTables.call (.ofA compiled.poissonCompare.trapFree) compiled.tables
    nofun).spec (fun _ _ _ _ => trivial) (fun _ _ _ _ _ h => h) (fun _ _ _ _ _ => rfl)

end Library.Numerics.Poisson.Comparison
