module

public import Demos.LineRatingForecast.Compiled
public import Demos.LineRatingForecast.Proof
public import Verified.Master

@[expose] public section

/-!
The master theorem of the forecast gate: the export `gate` of `compiled.module`, called from a
ready store with room for its allocation bound on any arguments, returns without a trap a result
that meets `GateClaim` of [the specification](Spec.lean).  An array argument in memory has fewer
than `2^29` elements, which gives the sizes that the proofs need.
-/

namespace Demos.LineRatingForecast

theorem gate_export :
    ({ name := "gate", funcIdx := 45 } : Wasm.Export) ∈ compiled.module.exports := by
  decide +kernel

/-- The export `gate`, called on the field `f`, the candidate `c` of `n` coefficients to a segment
of length `h`, the start interval `[lo, hi]`, the tube radius `rad`, and the temperature bound
`th`, returns `(status, B)` with `GateClaim`.  The status is 1 exactly for a malformed input or
`th` above `2 ^ 53`.  With status 0 or 3, a solution of `u' = F(u)` over the horizon exists from
every start in `[lo, hi]`, and every such solution ends at most `B`.  With status 0, `B ≤ th`,
and with status 3, `B > th`. -/
theorem gate_master :
    Verified.Master compiled.module compiled.tables "gate" compiled.gate.bound
      (fun _ : Array Float × Array Float × UInt64 × Float × Float × Float × Float × UInt64 => True)
      (fun x (y : UInt64 × Float) =>
        GateClaim x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2.1 x.2.2.2.2.2.2.1
          x.2.2.2.2.2.2.2 y) :=
  .of_trapFree (.ofA compiled.gate.trapFree) nofun gate_export
    (fun _ _ _ _ h => h) (fun _ _ _ _ _ h => h)
    fun _ _ _ x ⟨_, _, _, ⟨_, _, hf⟩, _, _, _, ⟨_, _, hc⟩, _⟩ _ => by
      have hfs := hf.values.size_lt_memory32
      have hcs := hc.values.size_lt_memory32
      simp only [Array.size_map] at hfs hcs
      exact gate_claim _ _ _ _ _ _ _ _ (by omega) (by omega)

#print axioms gate_master

end Demos.LineRatingForecast
