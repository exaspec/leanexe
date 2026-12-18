module

public import DirectX86.Branch
public import DirectX86.DecisionRun
public import DirectX86.Composition
public import DirectX86.Size

@[expose] public section

open X86 X86.Demo X86.User Wasm

namespace LeanExe.X86

variable {n : Nat} {m : Module} {index : Nat} {t : Decision n} {args : Fin n → UInt64}

/-- Every level consumes one unit of Talos fuel for the nested block. -/
theorem lowerBranch_run {α : Type} (args : Fin n → UInt64) (fuel : Nat)
    (st : Store α) (env : HostEnv α) (h : lowerBranch m index n = some t) :
    Wasm.run (fuel + t.depth + 1) m index st (params args).reverse env =
      .Success [.i64 (t.eval args)] st := by
  unfold lowerBranch at h
  obtain ⟨f, hf, h⟩ := Option.bind_eq_some_iff.mp h
  split at h <;> try contradiction
  rename_i sig
  obtain ⟨empty, hp, hr⟩ := sig
  obtain ⟨code, room⟩ := Decision.parse_ok h
  have len : f.numParams = (params args).reverse.length := by
    simp [Function.numParams, hp, params]
  obtain ⟨next, _, he⟩ := Decision.code_exec args m st env t (fuel + t.depth) 0
    (f.locals.map ValueType.zero) (by simpa using room) (by omega)
  simp only [Nat.add_zero, ← code] at he
  change exec _ m st (f.toLocals (params args)) f.body env = _ at he
  simp only [Wasm.run, empty, List.getElem?_nil, List.length_nil, Nat.sub_zero, hf, len,
    List.take_length, List.reverse_reverse, he, Decision.state, hr, List.length_cons,
    List.drop_length, List.append_nil, List.take_succ_cons, List.take_zero]

theorem emitBranch_some (args : Fin n → UInt64) (ht : lowerBranch m index n = some t)
    (h : fits (headerSize + 15 * (program (t.close args)).length)) :
    emitBranch m index args = some (executable (t.close args)) := by
  simp only [emitBranch, ht, ite_eq_left (fits_of_instructions _ h)]

theorem emitBranch_correct {bytes : List Byte} (h : emitBranch m index args = some bytes) :
    ∃ t : Decision n, lowerBranch m index n = some t ∧
      (∀ {α : Type} (fuel : Nat) (st : Store α) (env : HostEnv α),
        Wasm.run (fuel + t.depth + 1) m index st (params args).reverse env =
          .Success [.i64 (t.eval args)] st) ∧
      PrintsWhenRun (File.ofList bytes) (output (t.eval args)) := by
  unfold emitBranch at h
  split at h <;> try contradiction
  rename_i t ht
  dsimp only at h
  split at h <;> try contradiction
  rename_i size
  cases h
  refine ⟨t, ht, fun fuel st env => lowerBranch_run args fuel st env ht, ?_⟩
  unfold output
  rw [← Decision.close_eval]
  exact compilerCorrect (t.close args) size

theorem emitBranch_of_pure {bytes : List Byte} {aborts : Bool} {y : UInt64}
    (h : emitBranch m index args = some bytes)
    (source : ∀ (env : HostEnv Unit) (st : Store Unit),
      Runs aborts env m index st (params args).reverse fun final values =>
        final = st ∧ values.reverse = [.i64 y]) :
    PrintsWhenRun (File.ofList bytes) (output y) := by
  obtain ⟨t, _, run, prints⟩ := emitBranch_correct h
  have eq := result_of_runs (source .empty m.initialStore) t.depth (fun fuel => run fuel _ _)
  rw [← eq]
  exact prints

#print axioms emitBranch_of_pure

end LeanExe.X86
