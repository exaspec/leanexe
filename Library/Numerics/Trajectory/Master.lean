module

public import Library.Numerics.Trajectory.Compiled
public import Library.Numerics.Trajectory.Proof
public import Verified.Master

@[expose] public section

/-!
The master theorem of the trajectory checker: the export `certify` of `compiled.module`, called
from a ready store with room for its allocation bound on any arguments, returns without a trap a
status and bounds that meet `Certified` of [the specification](Spec.lean).  An array argument in
memory has fewer than `2^29` elements, which gives the sizes that the proofs need.
-/

namespace Library.Numerics.Trajectory

theorem certify_export :
    ({ name := "certify", funcIdx := 44 } : Wasm.Export) ∈ compiled.module.exports := by
  decide +kernel

/-- The export `certify`, called on the coefficients `f` of the field `F`, the coefficients `c`
of the candidate's segments, `n` coefficients to a segment, the segment length `h`, the initial
interval `[lo, hi]`, and the tube radius `rad`, returns `(status, E)` with `Certified`.  The
status is 0, 1, or 2, and 1 exactly when the input fails `Valid`.  Status 0 gives a bound for
every segment and status 2 for the segments before the first that failed.  For each bound
`0 ≤ E[k] < rad`, a solution of `u' = F(u)` on `[0, (k + 1) h]` exists from every value of
`[lo, hi]`, and every such solution lies within `E[k]` of the candidate's polynomial on segment
`k`. -/
theorem certify_master :
    Verified.Master compiled.module compiled.tables "certify" compiled.certify.bound
      (fun _ : Array Float × Array Float × UInt64 × Float × Float × Float × Float => True)
      (fun x (y : UInt64 × Array Float) =>
        Certified x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2.1 x.2.2.2.2.2.2 y.1 y.2) :=
  .of_trapFree (.ofA compiled.certify.trapFree) nofun certify_export
    (fun _ _ _ _ h => h) (fun _ _ _ _ _ h => h)
    fun _ _ _ x ⟨_, _, _, ⟨_, _, hf⟩, _, _, _, ⟨_, _, hc⟩, _⟩ _ => by
      have hfs := hf.values.size_lt_memory32
      have hcs := hc.values.size_lt_memory32
      simp only [Array.size_map] at hfs hcs
      exact certify_certified _ _ _ _ _ _ _ (by omega) (by omega)

#print axioms certify_master

end Library.Numerics.Trajectory
