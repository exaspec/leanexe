import TestSupport.ArtifactAudit

open Lean ArtifactAudit

def main (args : List String) : IO Unit := do
  let [key, input, output, obj] := args | throw (IO.userError "expected NAME BASE OUTPUT MODULE")
  initSearchPath (← findSysroot)
  let registry := (← IO.FS.lines "tests/verified/modules.txt").map (·.splitOn ":")
  let [row] := (registry.filter (·[2]! == key)).toList
    | throw (IO.userError s!"expected one registry entry for {key}")
  let src := row[1]!.toName
  let mod := obj.toName
  let env ← importModules #[{module := mod}] {}
  let fmt := `LeanExe.Optimization.OutputFormat.canonical
  checkRecipe env mod `base src `aggressive fmt input
  let dst ← localDecl env mod `optimized.module
  let target := mkApp2 (mkConst `LeanExe.Optimization.Context.result)
    (mkConst `base.module) (mkConst `change)
  unless dst.value? == some target do throw (IO.userError "expected a change to the O3 module")
  checkFile env mod `optimized src fmt output [`Translation.file, `base.file, `change]
  let valid ← checkProof env mod `optimized.validity []
  unless valid == mkApp (mkConst `Wasm.Encoding.Spec.Validity.Module) (mkConst `optimized.module) do
    throw (IO.userError "unexpected validity statement")
  let names ← entries env src `optimized (some mod)
  if key == "libwordreductions" then
    let file := #[mkConst `optimized.module, mkConst `optimized.bytes, mkConst fmt, mkConst `optimized.file]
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
  IO.println s!"{key}: checked O3, the translated file, Wasm validity, and {names.size} named transfers"
