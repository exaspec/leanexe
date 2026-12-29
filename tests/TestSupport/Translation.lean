module

public import Verified.Memory.Master
public import Verified.Wasi.ReflectValidity
public meta import Verified.Reflect.WasmToExpr
meta import all Verified.Memory.Optimized

@[expose] public section

open Wasm LeanExe.Optimization Verified.Memory

namespace Translation

private theorem encoded {p : Program} {bytes : List UInt8}
    (h : Encoding.programInto p [] = some bytes) : Encoding.Spec.Instrs bytes p := by
  rw [Encoding.programInto_eq] at h
  cases e : Encoding.program p with
  | error s => simp [e, Except.toOption] at h
  | ok v =>
    simp only [e, Except.toOption, Option.map_some, Option.some.injEq, List.append_nil] at h
    exact h ▸ v.property

private theorem sameBody {p q : Program} {bytes : List UInt8}
    (s : Encoding.programInto p [] = some bytes)
    (t : Encoding.programInto q [] = some bytes) : p = q := by
  have a := (Encoding.Decoder.instrs_seq (encoded s) _ (Nat.lt_succ_self _)).1 []
  have b := (Encoding.Decoder.instrs_seq (encoded t) _ (Nat.lt_succ_self _)).1 []
  exact (Prod.mk.inj (Prod.mk.inj (Except.ok.inj (a.symm.trans b))).1).1

def replace {m : Module} {p q : Program} (h : Context.Same m p q) : Context.Rewrite m :=
  fun r => match e : Encoding.programInto r [] with
    | none => ⟨_, Context.refl m r⟩
    | some bytes =>
      if a : Encoding.programInto p [] = some bytes then
        ⟨q, by rw [sameBody e a]; exact h⟩
      else ⟨_, Context.refl m r⟩

theorem loops {m : Module} {p q : Program} {bytes : List UInt8}
    (a : Encoding.programInto ((Context.chain (IntegerLoops.edit m) (foldIntervals m)) p).val []
      = some bytes)
    (b : Encoding.programInto q [] = some bytes) : Context.Same m p q :=
  sameBody a b ▸ ((Context.chain (IntegerLoops.edit m) (foldIntervals m)) p).property

theorem keep {m : Module} {i : Instruction} {p q : Program} (h : Context.Same m p q) :
    Context.Same m (i :: p) (i :: q) :=
  fun f => Sim.cons (fun _ _ _ => .inl rfl) (h f)

theorem nested {m : Module} {p q t : Program} (h : Context.Same m p q) :
    Context.Same m (.block 0 0 [.loop 0 0 p] :: t) (.block 0 0 [.loop 0 0 q] :: t) := by
  have body : ∀ fuel, SimOne fuel m m (.loop 0 0 p) (.loop 0 0 q) := by
    intro fuel
    induction fuel with
    | zero => exact SimOne.zero _ _ _ _
    | succ f ih => exact Sim.loop (h f) _ _ _ _ ih
  intro f
  refine Sim.cons ?_ (Context.refl m t f)
  cases f with
  | zero => exact SimOne.zero _ _ _ _
  | succ f => exact Sim.block (Sim.cons (body f) (Context.refl m [] f)) _ _ _ _

theorem file {src base : Module} {input output : ByteArray}
    (checked : Artifact src base input) (change : Context.Rewrite base)
    (limit : ∀ f ∈ src.funcs, f.locals.length ≤ Encoding.Decoder.maxLocals)
    (bytes : Encoding.encode (Context.result change) = .ok output) :
    Artifact src (Context.result change) output := by
  have eq := checked.equivalent.trans (Context.correct change (formsOfEncoding bytes))
  exact ⟨eq, bytes, Encoding.decode_encode _ _ (localsOfEquivalent eq limit) bytes⟩

#print axioms replace
#print axioms loops
#print axioms keep
#print axioms nested
#print axioms file

end Translation

end

open Lean Elab Term in
public meta def Translation.readModule (path : StrLit) : TermElabM Wasm.Module := do
  let some dir := (System.FilePath.mk (← readThe Core.Context).fileName).parent
    | throwError "no containing directory"
  let .ok m := Wasm.Encoding.decode (← IO.FS.readBinFile (dir / path.getString))
    | throwError "cannot decode {path}"
  return m

open Lean Elab Term in
elab "body_in% " path:str fn:str : term => do
  let m ← Translation.readModule path
  let [entry] := m.exports.filter (·.name == fn.getString)
    | throwError "expected one export {fn}"
  unless entry.funcIdx ≥ m.imports.length do throwError "imported function {fn}"
  let some f := m.funcs[entry.funcIdx - m.imports.length]?
    | throwError "missing function {fn}"
  return toExpr f.body

syntax "transfer_artifact " ident ident (" using " ident)? : command

open Lean Elab Command Wasm LeanExe.Optimization Verified.Memory in
elab_rules : command
  | `(transfer_artifact $out:ident $src:ident $[using $valid]?) => do
    let dst := mkIdent (out.getId ++ `module)
    let bytes := mkIdent (out.getId ++ `bytes)
    let file := mkIdent (out.getId ++ `file)
    let eq := mkIdent (out.getId ++ `equivalent)
    let runs := mkIdent (out.getId ++ `implements)
    elabCommand (← `(theorem $eq : Equivalent $src $dst := Artifact.equivalent $file))
    elabCommand (← `(theorem $runs {σ : Type} {env : Wasm.HostEnv σ} {entry : Nat}
        {st : Wasm.Store σ} {args : List Wasm.Value}
        {post : Wasm.Store σ → List Wasm.Value → Prop} {aborts : Bool}
        (h : Runs aborts env $src entry st args post) :
        ∃ m, Wasm.Encoding.decode $bytes = .ok m ∧ Runs aborts env m entry st args post :=
      Artifact.implements $file h))
    elabCommand (← `(#print axioms $file))
    elabCommand (← `(#print axioms $eq))
    elabCommand (← `(#print axioms $runs))
    Verified.Memory.transferEntries (← resolveGlobalConstNoOverload src)
      ((← getCurrNamespace) ++ out.getId) ((← getCurrNamespace) ++ eq.getId)
    if let some proof := valid then
      elabCommand (← `(theorem $(mkIdent (out.getId ++ `validity)) :
          Wasm.Encoding.Spec.Validity.Module $dst := $proof))
    else
      Verified.Wasi.Reflect.emitValidity out.getId (← resolveGlobalConstNoOverload dst)
    elabCommand (← `(#print axioms $(mkIdent (out.getId ++ `validity))))
