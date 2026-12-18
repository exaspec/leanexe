module

public import DirectX86.Linux
public import LeanExe.Pipeline.Aborts

@[expose] public section

/-! Compose the generated scalar call theorem with the direct backend.
The two proofs meet at a Talos call at a common fuel. -/

open Wasm X86 X86.Demo X86.User

namespace LeanExe.X86

/-- The result of any successful simulation at sufficiently large fuel
must be the word specified by the source theorem, even if that theorem
also allows an unreachable trap. -/
theorem result_of_runs {m : Module} {index : Nat} {vs : List Value} {x y : UInt64}
    {aborts : Bool} {st : Store Unit} {env : HostEnv Unit}
    (source : Runs aborts env m index st vs fun final values =>
      final = st ∧ values.reverse = [.i64 y])
    (extra : Nat) (sim : ∀ fuel, Wasm.run (fuel + extra + 1) m index st vs env = .Success [.i64 x] st) :
    x = y := by
  obtain ⟨n, hn⟩ := source
  specialize hn (n + extra + 1) (by omega)
  rw [sim] at hn
  rcases hn with ⟨_, _, h, _, hv⟩ | trap
  · cases h
    simpa using hv
  · cases aborts <;> simp [Trapped] at trap

/-- Supply the generated `pure` theorem at the argument tuple. No
unfolding of the original Lean function or its compiled body is needed. -/
theorem emit_of_pure {n : Nat} {m : Module} {index : Nat} {args : Fin n → UInt64}
    {bytes : List Byte} {aborts : Bool} {y : UInt64}
    (h : emit m index args = some bytes)
    (source : ∀ (env : HostEnv Unit) (st : Store Unit),
      Runs aborts env m index st (params args).reverse fun final values =>
        final = st ∧ values.reverse = [.i64 y]) :
    (∀ {α : Type} (fuel : Nat) (st : Store α) (env : HostEnv α),
      Wasm.run (fuel + 1) m index st (params args).reverse env = .Success [.i64 y] st) ∧
      PrintsWhenRun (File.ofList bytes) (output y) := by
  obtain ⟨t, _, run, prints⟩ := emit_correct h
  have eq := result_of_runs (source .empty m.initialStore) 0 (fun fuel => run fuel _ _)
  rw [← eq]
  exact ⟨fun fuel st env => run fuel st env, prints⟩

#print axioms emit_of_pure

end LeanExe.X86
