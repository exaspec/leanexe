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

private def batches (env : Environment) (mod ns : Name) (key : String) : IO Unit := do
  let lemma ← match key with
    | "libwordreductions" => pure `Translation.Bench.reductions
    | "folds" => pure `Translation.Bench.folds
    | "fold" => pure `Translation.Bench.foldRuns
    | _ => throw (IO.userError s!"no batch specification for {key}")
  checkInstance env mod (ns ++ `batches) lemma (fileArgs ns) [ns ++ `file]

private def runtime (mod : Name) : IO Unit := do
  let env ← importModules #[{module := mod}] {}
  for key in ["libwordreductions", "folds", "fold"] do
    let src ← source key
    let ns := key.toName
    checkRecipe env mod ns src `runtime fmt s!"build/optimized/Oruntime/{key}.wasm"
    let names ← entries env src ns (some mod)
    batches env mod ns key
    IO.println s!"{key}: checked runtime, {names.size} named transfers, and batch theorem"

def main (args : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  if let ["--runtime", obj] := args then return ← runtime obj.toName
  let [key, input, output, obj] := args | throw (IO.userError "expected NAME BASE OUTPUT MODULE")
  let src ← source key
  let mod := obj.toName
  let env ← importModules #[{module := mod}] {}
  checkRecipe env mod `base src `aggressive fmt input
  let _ ← entries env src `base (some mod)
  let dst ← localDecl env mod `optimized.module
  let target := mkApp2 (mkConst `LeanExe.Optimization.Context.result)
    (mkConst `base.module) (mkConst `change)
  unless dst.value? == some target do throw (IO.userError "expected a change to the O3 module")
  checkFile env mod `optimized src fmt output [`Translation.file, `base.file, `change]
  let valid ← checkProof env mod `optimized.validity []
  unless valid == mkApp (mkConst `Wasm.Encoding.Spec.Validity.Module) (mkConst `optimized.module) do
    throw (IO.userError "unexpected validity statement")
  let names ← entries env src `optimized (some mod)
  batches env mod `base key
  batches env mod `optimized key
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
  IO.println s!"{key}: checked O3, the translated file, Wasm validity, {names.size} named transfers, and both batch theorems"
