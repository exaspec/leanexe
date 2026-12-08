module

public import Library.Numerics.Positivity.Compiled
public import Library.Numerics.Positivity.Proof
public import Verified.Master

@[expose] public section

/-!
The master theorem of the positivity check: the export `check` of `compiled.module`, called from
a ready store on any arguments, returns without a trap a result that meets `CheckClaim` of
[the specification](Spec.lean).  The call allocates nothing: its bound is 0, by `check_bound`, so
the premise of room requires only that `top` lie within the memory's cap.  An array argument in
memory has fewer than `2^29` elements, which gives the size that the proof needs.
-/

namespace Library.Numerics.Positivity

/-- The check allocates nothing: its allocation bound is 0 on every argument. -/
theorem check_bound (x : Array Float × UInt64 × UInt64 × Float × Float × UInt64 × Float) :
    compiled.check.bound x = 0 :=
  compiled.check.bound_eq x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2.1 x.2.2.2.2.2.2

theorem check_export :
    ({ name := "check", funcIdx := 24 } : Wasm.Export) ∈ compiled.module.exports := by
  decide +kernel

/-- The export `check`, called on the patches `c` of `nx ny` coefficients on `[0, hx] × [0, hy]`,
`K` cells to a side, and the threshold `δ`, allocates nothing and returns `(status, L, k, s, r)`
with `CheckClaim`.  The status is 0, 1, 2, or 3, and 1 exactly when the input fails `Valid`.
With status 0, `L` is finite and at least `δ`, and the field of every patch lies at or above `L`
at every point of the box.  With status 3, `(s, r)` is a point of the box at which the field of
patch `k` lies below `δ`. -/
theorem check_master :
    Verified.Master compiled.module compiled.tables "check" (fun _ => 0)
      (fun _ : Array Float × UInt64 × UInt64 × Float × Float × UInt64 × Float => True)
      (fun x (y : UInt64 × Float × UInt64 × Float × Float) =>
        CheckClaim x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2.1 x.2.2.2.2.2.2 y) :=
  .of_trapFree (.ofA compiled.check.trapFree) nofun check_export
    (fun _ _ _ _ _ => trivial) (fun x _ _ _ _ h => by rw [check_bound x] at h; exact h)
    fun _ _ _ x ⟨_, _, _, ⟨_, _, hc⟩, _⟩ _ => by
      have hcs := hc.values.size_lt_memory32
      simp only [Array.size_map] at hcs
      exact check_claim _ _ _ _ _ _ _ (by omega)

#print axioms check_master
#print axioms check_bound

end Library.Numerics.Positivity
