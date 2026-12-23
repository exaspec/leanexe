module

public import DirectX86.Simulation
public import DirectX86.Emit
public import X86Demo.Proofs.Correct

@[expose] public section

open Wasm X86 X86.Demo X86.User

namespace LeanExe.X86

/-- The same word describes the result of Talos and the Linux process.
The latter uses Rattle's launch and reliable-output hypotheses. -/
theorem emit_correct {n : Nat} {m : Module} {index : Nat} {args : Fin n → UInt64}
    {bytes : List Byte} (h : emit m index args = some bytes) :
    ∃ t : Term n, lower m index n = some t ∧ (∀ {α : Type} (fuel : Nat) (st : Store α) (env : HostEnv α),
      Wasm.run (fuel + 1) m index st (params args).reverse env = .Success [.i64 (t.eval args)] st) ∧
      PrintsWhenRun (File.ofList bytes) (output (t.eval args)) := by
  unfold emit at h
  split at h <;> try contradiction
  rename_i t ht
  dsimp only at h
  split at h <;> try contradiction
  rename_i size
  cases h
  refine ⟨t, ht, fun fuel st env => lower_run args fuel m st env ht, ?_⟩
  unfold output
  rw [← Term.close_eval]
  exact compilerCorrect (t.close args) size

#print axioms emit_correct

end LeanExe.X86
