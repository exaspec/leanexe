module

public import DirectX86.Runtime
public import DirectX86.SymbolicRun
public import DirectX86.InlineRun
public import DirectX86.BranchProof

@[expose] public section

open Wasm X86 X86.Demo

namespace LeanExe.X86.Runtime

variable {n : Nat} {m : Module} {index : Nat} {t : Tree n}

/-- Translate once and then instantiate the Talos simulation for any
values in the incoming registers. -/
theorem lowerFunction_run (h : lowerFunction m index n = some t) :
    n ≤ 3 ∧ ∃ extra : Nat, ∀ (args : Fin n → UInt64) {α : Type} (fuel : Nat)
      (st : Store α) (env : HostEnv α),
      Wasm.run (fuel + extra + 1) m index st (params args).reverse env =
        .Success [.i64 (t.close args).eval.toUInt64] st := by
  unfold lowerFunction at h
  split at h <;> try contradiction
  refine ⟨by assumption, ?_⟩
  split at h
  · rename_i term ht
    cases h
    refine ⟨1, ?_⟩
    intro args α fuel st env
    rw [arithmetic_close, Term.close_eval, UInt64.toUInt64_toInt64]
    exact lowerCalls_run args fuel m st env ht
  · split at h
    · rename_i d hd
      cases h
      refine ⟨d.depth, ?_⟩
      intro args α fuel st env
      rw [decision_close, Decision.close_eval, UInt64.toUInt64_toInt64]
      exact lowerBranch_run args fuel st env hd
    · refine ⟨63, ?_⟩
      intro args α fuel st env
      exact Structured.lower_ok h args fuel st env

theorem result_of_pure {args : Fin n → UInt64} {aborts : Bool} {y : UInt64}
    (h : lowerFunction m index n = some t)
    (source : ∀ (env : HostEnv Unit) (st : Store Unit),
      Runs aborts env m index st (params args).reverse fun final values =>
        final = st ∧ values.reverse = [.i64 y]) :
    (t.close args).eval.toUInt64 = y := by
  obtain ⟨_, extra, run⟩ := lowerFunction_run h
  exact result_of_runs (source .empty m.initialStore) extra (fun fuel => run args fuel _ _)

#print axioms lowerFunction_run
#print axioms result_of_pure

end LeanExe.X86.Runtime
