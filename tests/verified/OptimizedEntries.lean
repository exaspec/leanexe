import Lean

/-! Compare the file audits with the source theorems.  Look for the module
argument in each conclusion independently of the generator's namespace
filters and argument positions. -/

open Lean

private def specs : Array Name := #[
  `LeanExe.Pipeline.ImplementsA, `LeanExe.Pipeline.ImplementsPureA, `Verified.ImplementsTables,
  `Verified.ImplementsStatic, `Verified.FunSpec, `Verified.Calls, `Verified.Call, `Verified.CallSpec,
  `Wasm.Runs]

def main (args : List String) : IO Unit := do
  let [dir] := args | throw <| IO.userError "expected the optimized file directory"
  initSearchPath (← findSysroot)
  let rows := (← IO.FS.lines "tests/verified/modules.txt").map (·.splitOn ":")
  let modules := (rows.map fun row => row[0]!.toName).toList.eraseDups
  let env ← importModules (modules.toArray.map ({module := ·})) {}
  let mut total := 0
  for row in rows do
    let src := row[1]!.toName
    let name := row[2]!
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
      expected := expected.push label
      total := total + 1
    let audit ← IO.ofExcept <| Json.parse (← IO.FS.readFile s!"{dir}/{name}.proofs.json")
    let actual ← IO.ofExcept <| audit.getObjValAs? (Array String) "proofs"
    unless actual.qsort (· < ·) == expected.qsort (· < ·) do
      let missing := expected.filter (!actual.contains ·)
      let extra := actual.filter (!expected.contains ·)
      throw <| IO.userError s!"{name}: expected {expected.size} proofs, got {actual.size}. \
        Missing {missing}, unexpected {extra}"
  IO.println s!"{dir}: {rows.size} file audits matched {total} named source theorems"
