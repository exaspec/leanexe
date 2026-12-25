module

public import LeanExe.Optimization.Profile
public import LeanExe.Pipeline.FileBytes
public import Verified.Memory.Transfer

@[expose] public section

/-! Verify the actual output of a registered optimization recipe. All
proofs start from the module constant in the registry. No generated
definition name, reflected byte theorem or export list is assumed. -/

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

end Verified.Memory
