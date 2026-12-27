import Lean

/-! Compare the file audits with the source theorems.  Look for the module
argument in each conclusion independently of the generator's namespace
filters and argument positions.  During replay, compare the byte literal with
the file and each theorem with the corresponding statement in its imports. -/

open Lean

private def specs : Array Name := #[
  `LeanExe.Pipeline.ImplementsA, `LeanExe.Pipeline.ImplementsPureA, `Verified.ImplementsTables,
  `Verified.ImplementsStatic, `Verified.FunSpec, `Verified.Calls, `Verified.Call, `Verified.CallSpec,
  `Wasm.Runs]

private def transferred (src : Name) : Expr → Expr
  | .forallE n t b bi => .forallE n t (transferred src b) bi
  | ty => mkAppN ty.getAppFn (ty.getAppArgs.map fun x =>
      if x.isConstOf src then mkConst `optimized.module else x)

private def localDecl (env : Environment) (mod decl : Name) : IO ConstantInfo := do
  let some idx := env.getModuleIdxFor? decl | throw (IO.userError s!"unknown declaration {decl}")
  unless env.header.moduleNames[idx.toNat]! == mod do
    throw (IO.userError s!"{decl} does not belong to {mod}")
  let some info := env.find? decl | throw (IO.userError s!"missing declaration {decl}")
  return info

private def checkProof (env : Environment) (mod decl : Name) (uses : List Name) : IO Expr := do
  let .thmInfo thm ← localDecl env mod decl | throw (IO.userError s!"expected theorem {decl}")
  let used := thm.value.getUsedConstants
  for dep in uses do
    unless used.contains dep do
      throw (IO.userError s!"{decl} does not use {dep}")
  return thm.type

private def checkBytes (env : Environment) (mod : Name) (path : String) : IO Unit := do
  let some lit := (← localDecl env mod `optimized.bytes).value?
    | throw (IO.userError "expected a definition of optimized.bytes")
  let some (_, values) := (lit.app1? ``ByteArray.mk).bind Expr.arrayLit?
    | throw (IO.userError "expected a byte array literal")
  let bytes ← IO.FS.readBinFile path
  unless values.length == bytes.size do throw (IO.userError s!"{path}: byte count differs")
  for e in values, b in bytes.data, i in [:bytes.size] do
    unless e == toExpr b do throw (IO.userError s!"{path}: proof differs at byte {i}")

private def checkArtifactTheorem (env : Environment) (mod decl lemma : Name) (artifact : Expr) :
    IO Unit := do
  let actual ← checkProof env mod decl [`optimized.file, lemma]
  let some info := env.find? lemma | throw (IO.userError s!"unknown theorem {lemma}")
  let mut ty := info.type
  for arg in artifact.getAppArgs.push (mkConst `optimized.file) do
    let .forallE _ _ body _ := ty | throw (IO.userError s!"unexpected type of {lemma}")
    ty := body.instantiate1 arg
  unless ty == actual do throw (IO.userError s!"{decl} changed the specification of {lemma}")

def main (args : List String) : IO Unit := do
  let dir :: rest := args | throw <| IO.userError "expected the optimized file directory"
  initSearchPath (← findSysroot)
  let registry := (← IO.FS.lines "tests/verified/modules.txt").map (·.splitOn ":")
  let (rows, modules, replay) ← match rest with
    | [] => pure (registry, (registry.map fun row => row[0]!.toName).toList.eraseDups.toArray, none)
    | [key, mod] => do
      let rows := registry.filter fun row => row[2]! == key
      unless rows.size == 1 do throw (IO.userError s!"expected one registry entry for {key}")
      pure (rows, #[mod.toName], some mod.toName)
    | _ => throw (IO.userError "expected DIR [NAME REPLAY_MODULE]")
  let env ← importModules (modules.map ({module := ·})) {}
  let mut total := 0
  for row in rows do
    let src := row[1]!.toName
    let name := row[2]!
    let audit ← IO.ofExcept <| Json.parse (← IO.FS.readFile s!"{dir}/{name}.proofs.json")
    if let some mod := replay then
      let recipe := (← IO.ofExcept <| audit.getObjValAs? String "recipe").toName
      let target := mkApp2 (mkConst `LeanExe.Optimization.Recipe.output)
        (mkConst (`LeanExe.Optimization.Recipe ++ recipe)) (mkConst src)
      let dst ← localDecl env mod `optimized.module
      unless dst.value? == some target do throw (IO.userError s!"{name}: wrong recipe or source")
      checkBytes env mod s!"{dir}/{name}.wasm"
      let fmt := if (audit.getObjValAs? String "locals").toOption == some "grouped" then
          `LeanExe.Optimization.OutputFormat.grouped else `LeanExe.Optimization.OutputFormat.canonical
      let file ← checkProof env mod `optimized.file [`Verified.Memory.certifyWith, `optimized.encoded]
      let artifact := mkApp4 (mkConst `Verified.Memory.Artifact) (mkConst src)
        (mkConst `optimized.module) (mkConst `optimized.bytes) (mkConst fmt)
      unless file == artifact do throw (IO.userError s!"{name}: unexpected file theorem")
      checkArtifactTheorem env mod `optimized.equivalent `Verified.Memory.Artifact.equivalent artifact
      checkArtifactTheorem env mod `optimized.implements `Verified.Memory.Artifact.implements artifact
    let some idx := env.getModuleIdxFor? src | throw <| IO.userError s!"unknown source {src}"
    let mut expected := #["file", "equivalent", "implements"]
    for decl in env.header.moduleData[idx.toNat]!.constNames do
      let some info := env.find? decl | continue
      unless info.isTheorem && info.levelParams.isEmpty do continue
      let conclusion := info.type.getForallBody
      let some spec := conclusion.getAppFn.constName? | continue
      unless specs.contains spec && conclusion.getAppArgs.any (·.isConstOf src) do continue
      let base := decl.getPrefix
      let label := if base.getPrefix == src.getPrefix then
          s!"{base.getString!}.{decl.getString!}" else decl.getString!
      if let some mod := replay then
        let dst := `optimized ++ label.toName
        let ty ← checkProof env mod dst [decl, `optimized.equivalent]
        unless ty == transferred src info.type do
          throw (IO.userError s!"{dst} changed the specification of {decl}")
      expected := expected.push label
      total := total + 1
    let actual ← IO.ofExcept <| audit.getObjValAs? (Array String) "proofs"
    unless actual.qsort (· < ·) == expected.qsort (· < ·) do
      let missing := expected.filter (!actual.contains ·)
      let extra := actual.filter (!expected.contains ·)
      throw <| IO.userError s!"{name}: expected {expected.size} proofs, got {actual.size}. \
        Missing {missing}, unexpected {extra}"
  match replay with
  | some mod => IO.println s!"{mod}: checked the file theorem and {total} named transfers"
  | none => IO.println s!"{dir}: {rows.size} file audits matched {total} named source theorems"
