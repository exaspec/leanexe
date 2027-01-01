import TestSupport.ArtifactAudit

open Lean ArtifactAudit

private def source (key : String) : IO Name := do
  let registry := (← IO.FS.lines "tests/verified/modules.txt").map (·.splitOn ":")
  let [row] := (registry.filter (·[2]! == key)).toList
    | throw (IO.userError s!"expected one registry entry for {key}")
  return row[1]!.toName

private def fmt := `LeanExe.Optimization.OutputFormat.canonical

private def fileArgs (ns : Name) : Array Expr :=
  #[mkConst (ns ++ `module), mkConst (ns ++ `bytes), mkConst fmt, mkConst (ns ++ `file)]

private def specifications (env : Environment) (mod ns src : Name) (key : String)
    (batches := true) : IO Nat := do
  let valid ← checkProof env mod (ns ++ `validity) []
  unless valid == mkApp (mkConst `Wasm.Encoding.Spec.Validity.Module) (mkConst (ns ++ `module)) do
    throw (IO.userError s!"{ns}: unexpected validity statement")
  if batches then
    let lemma ← match key with
      | "libwordreductions" => pure `Translation.Bench.reductions
      | "folds" => pure `Translation.Bench.folds
      | "fold" => pure `Translation.Bench.foldRuns
      | "signed" => pure `Translation.Trials.signedRuns
      | "wgsl" => pure `Translation.Trials.scanRuns
      | "drone" => pure `Translation.Trials.plannerRuns
      | _ => throw (IO.userError s!"no batch specification for {key}")
    checkInstance env mod (ns ++ `batches) lemma (fileArgs ns) [ns ++ `file]
  return (← entries env src ns (some mod)).size

private def runtime (mod : Name) : IO Unit := do
  let env ← importModules #[{module := mod}] {}
  for key in ["libwordreductions", "folds", "fold"] do
    let src ← source key
    let ns := key.toName
    checkRecipe env mod ns src `runtime fmt s!"build/optimized/Oruntime/{key}.wasm"
    let count ← specifications env mod ns src key
    IO.println s!"{key}: checked runtime, Wasm validity, {count} named transfers, and batch theorem"

private def single (env : Environment) (mod : Name) (name rule : String) : IO Unit := do
  let goal ← checkProof env mod `optimized.single [`Translation.single, `changed, `base.same]
  let m := mkConst `base.module
  let p := mkConst `before
  let q := mkConst `after
  unless goal == mkApp5 (mkConst `Translation.Single) m (mkConst `optimized.module)
      (toExpr name) p q do throw (IO.userError "wrong export or scope")
  let .thmInfo thm ← localDecl env mod `changed | throw (IO.userError "missing body proof")
  unless thm.type == mkApp3 (mkConst `LeanExe.Optimization.Context.Same) m p q do
    throw (IO.userError "unexpected body theorem")
  let edit ← localDecl env mod `change
  unless edit.value? == some (mkApp4 (mkConst `Translation.replace) m p q (mkConst `changed)) do
    throw (IO.userError "expected the replacement proved by changed")
  let _ ← checkProof env mod `optimized.same [`Translation.Single.eq, `optimized.single, `base.same]
  let _ ← checkProof env mod `optimized.encoded [`optimized.same]
  let _ ← checkProof env mod `optimized.file [`optimized.encoded]
  let used := thm.value.getUsedConstants
  let found := match rule with
    | "loop-length" => used.contains `Translation.loops
    | "scale-add" => used.contains `Translation.Step.multiply || used.contains `Translation.Step.call
    | _ => false
  unless found do throw (IO.userError s!"expected a proof by {rule}")

private def chain (env : Environment) (mod src : Name) (key output : String)
    (edits : List String) : IO Unit := do
  let rec parse : List String → IO (List (String × String))
    | [] => pure []
    | name :: rule :: rest => do
      unless ["loop-length", "scale-add"].contains rule do throw (IO.userError s!"unknown rule {rule}")
      return (name, rule) :: (← parse rest)
    | _ => throw (IO.userError "missing rule")
  let steps ← parse edits
  if steps.isEmpty then throw (IO.userError "empty chain")
  let batches := ["libwordreductions", "folds", "fold", "signed", "wgsl", "drone"].contains key
  let _ ← specifications env mod `base src key batches
  let path ← checkProof env mod `optimized.path [`base.same]
  unless path == mkApp3 (mkConst `Translation.Chain) (mkConst `base.module)
      (mkConst `optimized.module) (toExpr steps) do
    throw (IO.userError "unexpected export, rule or order in chain")
  checkFile env mod `optimized src fmt output
    [`Translation.Chain.file, `base.file, `optimized.path, `optimized.encoded]
  let count ← specifications env mod `optimized src key batches
  IO.println s!"{key}: checked {steps.length} ordered edits, both files, Wasm validity and {count} named transfers"

def main (args : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  if let ["--runtime", obj] := args then return ← runtime obj.toName
  if let "--chain" :: key :: input :: output :: obj :: edits := args then
    let src ← source key
    let mod := obj.toName
    let env ← importModules #[{module := mod}] {}
    checkRecipe env mod `base src `aggressive fmt input
    return ← chain env mod src key output edits
  let (request, rest) := match args with
    | "--single" :: name :: rule :: tail => (some (name, rule), tail)
    | _ => (none, args)
  let [key, input, output, obj] := rest | throw (IO.userError "expected NAME BASE OUTPUT MODULE")
  let src ← source key
  let mod := obj.toName
  let env ← importModules #[{module := mod}] {}
  checkRecipe env mod `base src `aggressive fmt input
  let _ ← specifications env mod `base src key request.isNone
  let dst ← localDecl env mod `optimized.module
  let target := mkApp2 (mkConst `LeanExe.Optimization.Context.result)
    (mkConst `base.module) (mkConst `change)
  unless dst.value? == some target do throw (IO.userError "expected a change to the O3 module")
  checkFile env mod `optimized src fmt output [`Translation.file, `base.file, `change]
  let count ← specifications env mod `optimized src key request.isNone
  if let some (name, rule) := request then
    single env mod name rule
    IO.println s!"{key}: checked {rule} on {name}, both files, Wasm validity, and {count} named transfers"
    return
  if key == "libwordreductions" then
    let file := fileArgs `optimized
    for name in [`sumArray_master, `productArray_master, `xorArray_master] do
      let original := `Library.Numerics.Reductions.Word ++ name
      let some info := env.find? original | throw (IO.userError s!"unknown theorem {original}")
      let args := info.type.getAppArgs
      unless info.type.isAppOfArity `Verified.Master 10 && args[4]!.isConstOf src do
        throw (IO.userError s!"unexpected source specification {original}")
      let inputs := #[mkConst src] ++ file ++ args.eraseIdx! 4 ++ #[mkConst original]
      checkInstance env mod (`Supplement ++ name) `Verified.Memory.Artifact.master inputs
        [`optimized.file, original]
    checkInstance env mod `Supplement.session `Reuse.sessionFor file [`optimized.file]
    IO.println s!"{key}: checked three mathematical specifications and the session theorem"
  IO.println s!"{key}: checked O3, the translated file, Wasm validity, {count} named transfers, and both batch theorems"
