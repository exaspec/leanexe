module

public import LeanExe.Encoding.Completeness.Into
public import LeanExe.Optimization.Profile
public meta import LeanExe.Optimization.Profile
public import LeanExe.Pipeline.FileBytes
public import Verified.Memory.Transfer
public import Verified.StaticImplements
public meta import Verified.Reflect.Definitions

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
structure Artifact (src dst : Module) (file : ByteArray) (fmt : OutputFormat := .canonical) :
    Prop where
  equivalent : Equivalent src dst
  encoded : fmt.locals.encode dst = .ok file
  decoded : Encoding.decode file = .ok dst

theorem certifyWith (fmt : OutputFormat) (r : Recipe) (src : Module) (file : ByteArray)
    (forms : Recipe.Forms src)
    (limit : ∀ f ∈ src.funcs, f.locals.length ≤ Encoding.Decoder.maxLocals)
    (bytes : fmt.locals.encode (r.output src) = .ok file) :
    Artifact src (r.output src) file fmt := by
  have eq := r.correct src forms (formsOfModuleBytes (fmt.locals.encode_correct _ _ bytes))
  exact ⟨eq, bytes, fmt.locals.decode_encode fmt.parses _ _ (localsOfEquivalent eq limit) bytes⟩

theorem certify (r : Recipe) (src : Module) (file : ByteArray)
    (forms : Recipe.Forms src)
    (limit : ∀ f ∈ src.funcs, f.locals.length ≤ Encoding.Decoder.maxLocals)
    (bytes : Encoding.encode (r.output src) = .ok file) :
    Artifact src (r.output src) file :=
  certifyWith .canonical r src file forms limit bytes

/-- A proof about the source call applies to the decoded optimized file.
The postcondition can mention the heap, host state or allocation budget. -/
theorem Artifact.implements {src dst : Module} {file : ByteArray} {fmt : OutputFormat}
    (a : Artifact src dst file fmt)
    {σ : Type} {env : HostEnv σ} {entry : Nat} {st : Store σ} {args : List Value}
    {post : Store σ → List Value → Prop} {aborts : Bool}
    (h : Runs aborts env src entry st args post) :
    ∃ m, Encoding.decode file = .ok m ∧ Runs aborts env m entry st args post :=
  ⟨dst, a.decoded, a.equivalent.transfer h⟩

/-- Replace the compiler's function list by its checked literals before
evaluating a rewrite that can inspect other functions in the module. -/
theorem module_eq_of_code {m stated : Module} (eq : m = stated) (fs : List Wasm.Function)
    {n : Nat} (count : m.funcs.length = n) (len : fs.length = n)
    (code : ∀ k < n, m.funcs[k]? = fs[k]?) :
    m = { stated with funcs := fs } := by
  have h : m.funcs = fs := by
    apply List.ext_getElem?
    intro i
    by_cases hi : i < n
    · exact code i hi
    · rw [List.getElem?_eq_none (by omega : m.funcs.length ≤ i),
          List.getElem?_eq_none (by omega : fs.length ≤ i)]
  rw [← eq, ← h]

private meta def reflected (env : Lean.Environment) (src : Lean.Name) : Bool :=
  src.getString! == "module" && env.contains (src.getPrefix ++ `module_eq_stated)

open Lean Elab Command in
private meta def literalInput (name src : Ident) (parent : Name) (count : Nat) :
    CommandElabM (Ident × Ident) := do
  let fs := mkIdent (name.getId ++ `functions)
  let codes := (List.range count).map fun i => mkConst (Reflect.codeName parent i)
  liftCoreM <| Reflect.addLiteral ((← getCurrNamespace) ++ fs.getId)
    (mkApp (mkConst ``List [.zero]) (mkConst ``Wasm.Function))
    (Reflect.listExpr (mkConst ``Wasm.Function) codes)
  let p ← `(fun i : Nat => ($src).funcs[i]? = ($fs)[i]?)
  let mut chain ← `(Wasm.Encoding.forall_lt_zero $p)
  for i in [0:count] do
    let step := mkIdent (Reflect.codeEqName parent i)
    chain ← `(Wasm.Encoding.forall_lt_succ (P := $p) (n := $(Lean.quote i)) $chain $step)
  let input := mkIdent (name.getId ++ `input)
  let eq := mkIdent (name.getId ++ `input_eq)
  let stated := mkIdent (parent ++ `moduleStated)
  elabCommand (← `(noncomputable def $input : Wasm.Module := { $stated with funcs := $fs }))
  elabCommand (← `(theorem $eq : $src = $input :=
    module_eq_of_code $(mkIdent (parent ++ `module_eq_stated)) $fs
      $(mkIdent (parent ++ `funcs_count)) rfl $chain))
  return (input, eq)

open Lean Elab Command in
/-- Native evaluation proposes the parts.  Each body proof evaluates the
recipe on the input module and checks one encoding.  The final comparison
uses the assembled literal bytes, so it never repeats those evaluations. -/
private meta def checkEncoding (name src r target bytes : Ident) (grouped : Bool) :
    CommandElabM Unit := do
  let fmt := mkIdent (if grouped then ``OutputFormat.grouped else ``OutputFormat.canonical)
  let encoder := if grouped then OutputFormat.grouped else OutputFormat.canonical
  let base := (← getCurrNamespace) ++ name.getId
  let source ← resolveGlobalConstNoOverload src
  let parent := source.getPrefix
  let evaluated ← liftTermElabM (Reflect.evalModule (base ++ `module))
  let .ok (sections, bodies, data) := encoder.locals.encodeParts evaluated
    | throwError "optimized_file: cannot encode the result"
  let localId := fun n : Name => mkIdent (name.getId ++ n)
  let sectionsId := localId `sections
  let bodiesId := localId `bodies
  let dataId := localId `data
  let byteList := mkApp (mkConst ``List [.zero]) (mkConst ``UInt8)
  let parts := mkApp (mkConst ``List [.zero]) byteList
  liftCoreM do
    Reflect.addLiteral (base ++ `sections) parts (toExpr sections)
    Reflect.addLiteral (base ++ `bodies) parts (toExpr bodies)
    Reflect.addLiteral (base ++ `data) byteList (toExpr data)
  let mut input := src
  let mut same ← `((rfl : $src = $src))
  let mut forms ← `(by decide +kernel)
  let mut limit ← `(by decide +kernel)
  if reflected (← getEnv) source then
    let (literal, eq) ← literalInput name src parent bodies.length
    input := literal
    same ← `($eq)
    let encoded := mkIdent (parent ++ `encoded)
    forms ← `(formsOfEncoding (And.left $encoded))
    limit ← `(And.right $encoded)
  let out := localId `output
  elabCommand (← `(noncomputable def $out : Wasm.Module := Recipe.output $r $input))
  let p ← `(fun i : Nat => ($fmt).locals.funcOk ($out).funcs[i]! ($bodiesId)[i]! = true)
  let mut chain ← `(Wasm.Encoding.forall_lt_zero $p)
  for i in [0:bodies.length] do
    let step := localId (Name.mkSimple s!"body_{i}")
    let k := Lean.quote i
    elabCommand (← `(theorem $step :
        ($fmt).locals.funcOk ($out).funcs[$k]! ($bodiesId)[$k]! = true := by
      rw [Wasm.Encoding.LocalFormat.funcOk_eq_into]
      decide +kernel))
    chain ← `(Wasm.Encoding.forall_lt_succ (P := $p) (n := $k) $chain $step)
  let encoded := localId `encoded
  elabCommand (← `(theorem $encoded :
      ($fmt).locals.encode $out =
        .ok ⟨(Wasm.Encoding.assemble $sectionsId $bodiesId $dataId).toArray⟩ ∧
      ∀ f ∈ ($out).funcs, f.locals.length ≤ Wasm.Encoding.Decoder.maxLocals := by
    have count : ($out).funcs.length = ($bodiesId).length := by decide +kernel
    exact ($fmt).locals.encode_of_parts $out $sectionsId $bodiesId $dataId
      (by decide +kernel) (by decide +kernel) count (by decide +kernel)
      (by rw [count]; exact $chain)))
  elabCommand (← `(theorem $(localId `file) : Artifact $src $target $bytes $fmt :=
    certifyWith $fmt $r $src $bytes $forms $limit
      ((congrArg (fun m => ($fmt).locals.encode (Recipe.output $r m)) $same).trans
        (file_eq_of_result (And.left $encoded) (by decide +kernel)))))

open Lean Meta Elab Command in
/-- Transfer reflected entry contracts and application theorems defined
beside the source module. Match the actual module argument, since several
compiled programs may share an import. Keep the binders of direct calls. -/
private meta def transferEntries (src out eq : Name) : CommandElabM Unit := do
  let env ← getEnv
  let some idx := env.getModuleIdxFor? src | return
  let isReflected := reflected env src
  let parent := src.getPrefix
  let ns := if isReflected then parent.getPrefix else parent
  for old in env.header.moduleData[idx.toNat]!.constNames do
    let .str base kind := old | continue
    let entry := isReflected && base.getPrefix == parent &&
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
      | some ``Verified.FunSpec => some (``Equivalent.funSpec, 0)
      | some ``Verified.Calls => some (``Equivalent.calls, 1)
      | some ``Verified.Call => some (``Equivalent.call, 4)
      | some ``Verified.CallSpec => some (``Equivalent.callSpec, 4)
      | some ``Wasm.Runs => some (``Equivalent.transfer, 3)
      | _ => none) | continue
    unless ty.getAppArgs[pos]!.isConstOf src do continue
    let target := if entry then out ++ Name.mkSimple base.getString! else out
    let newName := target ++ Name.mkSimple kind
    liftTermElabM do
      let proof ← forallTelescope info.type fun xs conclusion => do
        let transfer ← mkAppM lemmaName #[mkConst eq]
        -- Infer the representation instances from the source theorem.  Repeating
        -- type class search can fail on a large tuple or choose a different instance.
        let (args, _, _) ← forallMetaTelescope (← inferType transfer)
        unless ← isDefEq (← inferType args.back!) conclusion do
          throwError "optimized_file: {lemmaName} cannot transfer {old}"
        let applied := mkApp (mkAppN transfer args.pop) (mkAppN (mkConst old) xs)
        mkLambdaFVars xs (← instantiateMVars applied)
      let type ← instantiateMVars (← inferType proof)
      addDecl (.thmDecl {name := newName, levelParams := [], type, value := proof})
    elabCommand (← `(#print axioms $(mkIdent newName)))

/-- `optimized_file opt Mod.compiled.module reuse "output.wasm"`
defines `opt.module`, `opt.bytes` and `opt.file`. The proof checks
the concrete recipe independently of the emitter and size report.
`grouped_file` uses the same recipe and checks grouped local declarations. -/
syntax (name := optimizedFileCmd) "optimized_file " ident ident ident str : command
syntax (name := groupedFileCmd) "grouped_file " ident ident ident str : command

open Lean Elab Command in
@[command_elab optimizedFileCmd, command_elab groupedFileCmd]
meta def elabOptimizedFile : CommandElab := fun stx => do
  let (name, src, recipe, path, grouped) ← match stx with
    | `(optimized_file $name $src $recipe $path) => pure (name, src, recipe, path, false)
    | `(grouped_file $name $src $recipe $path) => pure (name, src, recipe, path, true)
    | _ => throwUnsupportedSyntax
  let target := mkIdent (name.getId ++ `module)
  let bytes := mkIdent (name.getId ++ `bytes)
  let file := mkIdent (name.getId ++ `file)
  let equivalent := mkIdent (name.getId ++ `equivalent)
  let implements := mkIdent (name.getId ++ `implements)
  let r := mkIdent (`LeanExe.Optimization.Recipe ++ recipe.getId)
  elabCommand (← `(def $target : Wasm.Module := Recipe.output $r $src))
  elabCommand (← `(def $bytes : ByteArray := binary_file% $path))
  checkEncoding name src r target bytes grouped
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
