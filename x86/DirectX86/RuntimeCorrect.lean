module

public import DirectX86.RuntimeRun
public import DirectX86.RuntimeProof

@[expose] public section

open X86 X86.User X86.Demo Wasm

namespace LeanExe.X86.Runtime

variable {n : Nat} {m : Module} {index : Nat} {t : Tree n}

/-- The body passes its result in RAX to any verified continuation. This
specification ends before RET and assumes Rattle's stack and code layout. -/
def Computes (code : Code) (args : Fin n → UInt64) (y : UInt64) : Prop :=
  ∀ {X : Setting} {rest : Code} {g : Registers} {stack : List U64} {out : Traces},
    (∀ i, g.get (reg i) = (args i).toBitVec) →
    g.get .rsp = pointer stack →
    stack.length + (assemble code).length ≤ X.file.length →
    (∀ cur, Kept g cur → cur.get .rsp = pointer stack →
      cur.get .rax = y.toBitVec → Ends X rest cur stack out) →
    Ends X (code ++ rest) g stack out

theorem computes (t : Tree n) (args : Fin n → UInt64) :
    Computes t.code args (t.close args).eval.toUInt64 := by
  intro X rest g stack out inputs rsp room k
  exact body_correct t inputs (.refl g) rsp room k

theorem computes_of_pure {args : Fin n → UInt64} {aborts : Bool} {y : UInt64}
    (h : lowerFunction m index n = some t)
    (source : ∀ (env : HostEnv Unit) (st : Store Unit),
      Runs aborts env m index st (params args).reverse fun final values =>
        final = st ∧ values.reverse = [.i64 y]) :
    Computes t.code args y := by
  rw [← result_of_pure h source]
  exact computes t args

/-- The decoder and emitter fix a single instruction sequence before the
arguments are chosen. The final byte is RET. Only the preceding body is
covered by the continuation proof. -/
theorem fromWasm_correct {src name bytes} (h : fromWasm src name = .ok bytes) :
    ∃ m index n, ∃ (t : Tree n) (extra : Nat),
      Wasm.Encoding.decode src = .ok m ∧ m.findExport name = some index ∧
      lowerFunction m index n = some t ∧ n ≤ 3 ∧ bytes = assemble t.code ++ [0xc3] ∧
      ∀ args : Fin n → UInt64, ∃ y : UInt64, Computes t.code args y ∧
        ∀ {α : Type} (fuel : Nat) (st : Store α) (env : HostEnv α),
          Wasm.run (fuel + extra + 1) m index st (params args).reverse env =
            .Success [.i64 y] st := by
  unfold fromWasm at h
  cases hd : Wasm.Encoding.decode src with
  | error err => rw [hd] at h; contradiction
  | ok m =>
    rw [hd] at h
    cases he : m.findExport name with
    | none => simp [Except.mapError, Bind.bind, Except.bind, he] at h
    | some index =>
      cases hf : m.funcs[index]? with
      | none => simp [Except.mapError, Bind.bind, Except.bind, he, hf] at h
      | some f =>
        cases ht : lowerFunction m index f.numParams with
        | none => simp [Except.mapError, Bind.bind, Except.bind, he, hf, ht] at h
        | some t =>
          simp [Except.mapError, Bind.bind, Except.bind, he, hf, ht] at h
          cases h
          obtain ⟨bound, extra, run⟩ := lowerFunction_run ht
          exact ⟨m, index, _, t, extra, rfl, he, ht, bound, functionBytes_eq t,
            fun args => ⟨_, computes t args, fun fuel st env => run args fuel st env⟩⟩

def Emitted (m : Module) (name : String) (t : Tree n) : Prop :=
  ∀ src, Wasm.Encoding.decode src = .ok m → fromWasm src name = .ok (functionBytes t)

/-- Check the existence of a single function body before introducing
universally quantified runtime arguments. -/
theorem emitted_of_isSome {name : String} (exported : m.findExport name = some index)
    (arity : m.funcs[index]?.map (·.numParams) = some n)
    (ok : (lowerFunction m index n).isSome = true) :
    ∃ t : Tree n, lowerFunction m index n = some t ∧ Emitted m name t := by
  obtain ⟨f, hf, rfl⟩ := Option.map_eq_some_iff.mp arity
  obtain ⟨t, ht⟩ := Option.isSome_iff_exists.mp ok
  refine ⟨t, ht, ?_⟩
  intro src hd
  simp [fromWasm, hd, Except.mapError, Bind.bind, Except.bind, exported, hf, ht]
  rfl

#print axioms fromWasm_correct
#print axioms computes_of_pure
#print axioms emitted_of_isSome

end LeanExe.X86.Runtime
