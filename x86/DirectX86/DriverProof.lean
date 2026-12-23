module

public import DirectX86.Driver
public import DirectX86.BranchProof
public import DirectX86.InlineProof

@[expose] public section

open X86 X86.User X86.Demo Wasm

namespace LeanExe.X86

variable {src : ByteArray} {name : String} {args : Array UInt64} {bytes : List Byte}

/-- A successful translation of Wasm bytes identifies an export and one
word. For every store and environment, Talos returns that word at all
sufficiently large fuel levels. The Linux program prints the same word. -/
theorem fromWasm_correct (h : fromWasm src name args = .ok bytes) :
    ∃ m index x extra, Wasm.Encoding.decode src = .ok m ∧ m.findExport name = some index ∧
      (∀ {α : Type} (fuel : Nat) (st : Store α) (env : HostEnv α),
        Wasm.run (fuel + extra + 1) m index st (params (fun i : Fin args.size => args[i])).reverse env =
          .Success [.i64 x] st) ∧
      PrintsWhenRun (File.ofList bytes) (output x) := by
  obtain ⟨m, index, decoded, exported, emitted⟩ := fromWasm_emit h
  rcases emitted with straight | branch | calls
  · obtain ⟨t, _, run, prints⟩ := emit_correct straight
    exact ⟨m, index, _, 0, decoded, exported, fun fuel st env => run fuel st env, prints⟩
  · obtain ⟨t, _, run, prints⟩ := emitBranch_correct branch
    exact ⟨m, index, _, t.depth, decoded, exported, fun fuel st env => run fuel st env, prints⟩
  · obtain ⟨t, _, run, prints⟩ := emitCalls_correct calls
    exact ⟨m, index, _, 1, decoded, exported, fun fuel st env => run fuel st env, prints⟩

/-- Use the source call theorem without choosing a lowering pass. -/
theorem fromWasm_of_pure {m : Module} {index : Nat} {aborts : Bool} {y : UInt64}
    (h : fromWasm src name args = .ok bytes)
    (decoded : Wasm.Encoding.decode src = .ok m) (exported : m.findExport name = some index)
    (source : ∀ (env : HostEnv Unit) (st : Store Unit),
      Runs aborts env m index st (params (fun i : Fin args.size => args[i])).reverse fun final values =>
        final = st ∧ values.reverse = [.i64 y]) :
    PrintsWhenRun (File.ofList bytes) (output y) := by
  obtain ⟨_, _, _, extra, hd, he, run, prints⟩ := fromWasm_correct h
  rw [decoded] at hd
  cases hd
  rw [exported] at he
  cases he
  have eq := result_of_runs (source .empty m.initialStore) extra (fun fuel => run fuel _ _)
  rw [← eq]
  exact prints

#print axioms fromWasm_correct
#print axioms fromWasm_of_pure

end LeanExe.X86
