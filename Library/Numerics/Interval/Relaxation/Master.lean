module

public import Library.Numerics.Interval.Relaxation.Compiled
public import Library.Numerics.Interval.Relaxation.Proof
public import Verified.Master

@[expose] public section

/-!
The master theorems of the tanh relaxations: the exports `tanhRelax` and `tanhCheck` of
`compiled.module`, called from a ready store on any arguments, return without a trap and without
allocating a result that `TanhRelaxSpec` or `TanhCheckSpec` describes.  An array in memory has
fewer than `2^29` elements, which gives the size premise of `tanhCheck_spec`.
-/

namespace Library.Numerics.Interval.Relaxation

open LeanExe.Pipeline Library.Numerics.Interval

theorem tanhRelax_export :
    ({ name := "tanhRelax", funcIdx := 36 } : Wasm.Export) ∈ compiled.module.exports := by
  decide +kernel

theorem tanhCheck_export :
    ({ name := "tanhCheck", funcIdx := 43 } : Wasm.Export) ∈ compiled.module.exports := by
  decide +kernel

theorem size_of_borrowed {heap : Heap} {store : Wasm.Store Unit} {vs : List Wasm.Value}
    {xs : Array Float} (h : Represent.borrowed heap store vs xs) : xs.size < 2 ^ 29 := by
  obtain ⟨_, _, hxs⟩ := h
  have := hxs.values.size_lt_memory32
  simp only [Array.size_map] at this
  omega

/-- **The relaxation.**  The export `tanhRelax`, called on floats `l` and `u`, returns without a
trap a relaxation that `TanhRelaxSpec` describes: status 3 exactly unless `l` and `u` are finite
with `l ≤ u`; for status 0, finite coefficients of two parallel lines whose slope is at most
`tanh'` on `[l, u]` and with `aL z + bL ≤ tanh z ≤ aU z + bU` at every `z` of `[l, u]`; and status
0 for finite `l ≤ u` of magnitude at most `2^500`. -/
theorem tanhRelax_master :
    Verified.Master compiled.module compiled.tables "tanhRelax" compiled.tanhRelax.bound
      (fun _ : Float × Float => True) (fun x R => TanhRelaxSpec x.1 x.2 R) :=
  .of_trapFree (.ofA compiled.tanhRelax.trapFree) nofun tanhRelax_export
    (fun _ _ _ _ _ => trivial) (fun _ _ _ _ _ h => h) fun _ _ _ x _ _ => tanhRelax_spec x.1 x.2

#print axioms tanhRelax_master

/-- **The checker.**  The export `tanhCheck`, called on a partition `x` and coefficients `aL`,
`bL`, `aU`, `bU`, returns without a trap a status that `TanhCheckSpec` describes: 3 exactly for
invalid input, 2 for a proposal that it does not certify, and 0 only when
`aL z + bL ≤ tanh z ≤ aU z + bU` holds at every real `z` from the first to the last node. -/
theorem tanhCheck_master :
    Verified.Master compiled.module compiled.tables "tanhCheck" compiled.tanhCheck.bound
      (fun _ : Array Float × Float × Float × Float × Float => True)
      (fun x s => TanhCheckSpec x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2 s) :=
  .of_trapFree (.ofA compiled.tanhCheck.trapFree) nofun tanhCheck_export
    (fun _ _ _ _ _ => trivial) (fun _ _ _ _ _ h => h)
    fun _ _ _ _ ⟨_, _, _, h1, _⟩ _ => tanhCheck_spec (size_of_borrowed h1 |>.trans (by norm_num))

#print axioms tanhCheck_master

end Library.Numerics.Interval.Relaxation
