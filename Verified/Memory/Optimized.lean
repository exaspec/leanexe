module

public import LeanExe.Optimization.Profile
public import LeanExe.Pipeline.FileBytes
public import Verified.Memory.Transfer
public import Verified.StaticImplements

@[expose] public section

/-! Verify the actual output of a registered optimization recipe. All
proofs start from the module constant in the registry. No generated
definition name, reflected byte theorem or export list is assumed. -/

namespace LeanExe.Optimization.Equivalent

open Wasm LeanExe.Pipeline Verified

variable {m n : Module} (eq : Equivalent m n)
  {α β : Type} [Represent α] [Represent β] {aborts : Bool} {entry : Nat}
  {f : α → β} {tables : List (UInt64 × Array UInt64)}
  {pre : α → Heap → Store Unit → Prop}
  {post : α → Heap → Store Unit → Heap → Store Unit → Prop}

include eq

theorem tableEntry (source : ImplementsTables aborts m entry f tables pre post) :
    ImplementsTables aborts n entry f tables pre post := by
  intro env store heap params x atHeap before borrowed args separate cap
  apply eq.transfer
  apply source env store heap params x atHeap before borrowed args separate
  rw [← eq.metadata]
  exact cap

theorem staticEntry {pool : Bytes.LiteralPool}
    (source : ImplementsStatic pool aborts m entry f tables pre post) :
    ImplementsStatic pool aborts n entry f tables pre post := by
  intro env store heap params x atHeap before input borrowed args separate cap
  apply eq.transfer
  apply source env store heap params x atHeap before input borrowed args separate
  rw [← eq.metadata]
  exact cap

end LeanExe.Optimization.Equivalent

namespace Verified.Memory

open LeanExe.Optimization LeanExe.Pipeline Wasm

/-- Pin the optimized module to both its source and the literal file. -/
structure Artifact (src dst : Module) (file : ByteArray) : Prop where
  equivalent : Equivalent src dst
  encoded : Encoding.encode dst = .ok file
  decoded : Encoding.decode file = .ok dst

theorem certify (r : Recipe) (src : Module) (file : ByteArray)
    (forms : Recipe.Forms src)
    (limit : ∀ f ∈ src.funcs, f.locals.length ≤ Encoding.Decoder.maxLocals)
    (bytes : Encoding.encode (r.output src) = .ok file) :
    Artifact src (r.output src) file := by
  have eq := r.correct src forms (formsOfEncoding bytes)
  exact ⟨eq, bytes, Encoding.decode_encode _ _ (localsOfEquivalent eq limit) bytes⟩

/-- A proof about the source call applies to the decoded optimized file.
The postcondition can mention the heap, host state or allocation budget. -/
theorem Artifact.implements {src dst : Module} {file : ByteArray} (a : Artifact src dst file)
    {σ : Type} {env : HostEnv σ} {entry : Nat} {st : Store σ} {args : List Value}
    {post : Store σ → List Value → Prop} {aborts : Bool}
    (h : Runs aborts env src entry st args post) :
    ∃ m, Encoding.decode file = .ok m ∧ Runs aborts env m entry st args post :=
  ⟨dst, a.decoded, a.equivalent.transfer h⟩

open Lean Meta Elab Command in
/-- Transfer reflected entry contracts and application theorems defined
beside the source module. Match the actual module argument, since several
compiled programs may share an import. Keep the binders of direct calls. -/
private meta def transferEntries (src out eq : Name) : CommandElabM Unit := do
  let env ← getEnv
  let some idx := env.getModuleIdxFor? src | return
  let reflected := src.getString! == "module"
  let parent := src.getPrefix
  let ns := if reflected then parent.getPrefix else parent
  for old in env.header.moduleData[idx.toNat]!.constNames do
    let .str base kind := old | continue
    let entry := reflected && base.getPrefix == parent &&
      (kind == "implements" || kind == "trapFree" || kind == "pure")
    unless entry || base == ns do continue
    let some info := env.find? old | continue
    unless info.isTheorem && info.levelParams.isEmpty do continue
    let ty := info.type.getForallBody
    let some (lemmaName, pos) := (match ty.getAppFn.constName? with
      | some ``LeanExe.Pipeline.ImplementsA => some (``Equivalent.heapEntry, 5)
      | some ``LeanExe.Pipeline.ImplementsPureA => some (``Equivalent.pureEntry, 5)
      | some ``Verified.ImplementsTables => some (``Equivalent.tableEntry, 5)
      | some ``Verified.ImplementsStatic => some (``Equivalent.staticEntry, 6)
      | some ``Verified.CallSpec => some (``Equivalent.callSpec, 4)
      | some ``Wasm.Runs => some (``Equivalent.transfer, 3)
      | _ => none) | continue
    unless ty.getAppArgs[pos]!.isConstOf src do continue
    let target := if entry then out ++ Name.mkSimple base.getString! else out
    let newName := target ++ Name.mkSimple kind
    liftTermElabM do
      let proof ← forallTelescope info.type fun xs _ => do
        let applied ← mkAppM lemmaName #[mkConst eq, mkAppN (mkConst old) xs]
        mkLambdaFVars xs (← instantiateMVars applied)
      let type ← instantiateMVars (← inferType proof)
      addDecl (.thmDecl {name := newName, levelParams := [], type, value := proof})
    elabCommand (← `(#print axioms $(mkIdent newName)))

/-- `optimized_file opt Mod.compiled.module reuse "output.wasm"`
defines `opt.module`, `opt.bytes` and `opt.file`. The proof checks
the concrete recipe independently of the emitter and size report. -/
syntax (name := optimizedFileCmd) "optimized_file " ident ident ident str : command

open Lean Elab Command in
@[command_elab optimizedFileCmd] meta def elabOptimizedFile : CommandElab := fun stx => do
  let `(optimized_file $name $src $recipe $path) := stx | throwUnsupportedSyntax
  let target := mkIdent (name.getId ++ `module)
  let bytes := mkIdent (name.getId ++ `bytes)
  let file := mkIdent (name.getId ++ `file)
  let equivalent := mkIdent (name.getId ++ `equivalent)
  let implements := mkIdent (name.getId ++ `implements)
  let r := mkIdent (`LeanExe.Optimization.Recipe ++ recipe.getId)
  elabCommand (← `(def $target : Wasm.Module := Recipe.output $r $src))
  elabCommand (← `(def $bytes : ByteArray := binary_file% $path))
  elabCommand (← `(theorem $file : Artifact $src $target $bytes :=
    certify $r $src $bytes (by decide +kernel) (by decide +kernel)
      (encode_eq_of_toList (by decide +kernel))))
  elabCommand (← `(theorem $equivalent : Equivalent $src $target := Artifact.equivalent $file))
  elabCommand (← `(theorem $implements {σ : Type} {env : Wasm.HostEnv σ} {entry : Nat}
      {st : Wasm.Store σ} {args : List Wasm.Value}
      {post : Wasm.Store σ → List Wasm.Value → Prop} {aborts : Bool}
      (h : Runs aborts env $src entry st args post) :
      ∃ m, Wasm.Encoding.decode $bytes = .ok m ∧ Runs aborts env m entry st args post :=
    Artifact.implements $file h))
  elabCommand (← `(#print axioms $file))
  elabCommand (← `(#print axioms $equivalent))
  elabCommand (← `(#print axioms $implements))

  transferEntries (← resolveGlobalConstNoOverload src)
    ((← getCurrNamespace) ++ name.getId) ((← getCurrNamespace) ++ equivalent.getId)

end Verified.Memory
