module

public import DirectX86.InlineRun
public import DirectX86.Composition
public import DirectX86.Size

@[expose] public section

open Wasm X86 X86.Demo X86.User

namespace LeanExe.X86

variable {n : Nat}

variable {m : Module} {index : Nat} {args : Fin n → UInt64}

theorem emitCalls_some {t : Term n} (args : Fin n → UInt64) (ht : lowerCalls m index n = some t)
    (h : fits (headerSize + 15 * (program (t.close args)).length)) :
    emitCalls m index args = some (executable (t.close args)) := by
  simp only [emitCalls, ht, ite_eq_left (fits_of_instructions _ h)]

theorem emitCalls_correct {bytes : List Byte} (h : emitCalls m index args = some bytes) :
    ∃ t : Term n, lowerCalls m index n = some t ∧
      (∀ {α : Type} (fuel : Nat) (st : Store α) (env : HostEnv α),
        Wasm.run (fuel+2) m index st (params args).reverse env =
          .Success [.i64 (t.eval args)] st) ∧
      PrintsWhenRun (File.ofList bytes) (output (t.eval args)) := by
  unfold emitCalls at h
  split at h <;> try contradiction
  rename_i t ht
  dsimp only at h
  split at h <;> try contradiction
  rename_i size
  cases h
  refine ⟨t, ht, fun fuel st env => lowerCalls_run args fuel m st env ht, ?_⟩
  unfold output
  rw [← Term.close_eval]
  exact compilerCorrect (t.close args) size

theorem emitCalls_of_pure {bytes : List Byte} {aborts : Bool} {y : UInt64}
    (h : emitCalls m index args = some bytes)
    (source : ∀ (env : HostEnv Unit) (st : Store Unit),
      Runs aborts env m index st (params args).reverse fun final values =>
        final = st ∧ values.reverse = [.i64 y]) :
    PrintsWhenRun (File.ofList bytes) (output y) := by
  obtain ⟨t, _, run, prints⟩ := emitCalls_correct h
  have eq := result_of_runs (source .empty m.initialStore) 1 (fun fuel => run fuel _ _)
  rw [← eq]
  exact prints

#print axioms emitCalls_of_pure

end LeanExe.X86
