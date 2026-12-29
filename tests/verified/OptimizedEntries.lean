import TestSupport.ArtifactAudit

open Lean ArtifactAudit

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
      let fmt := if (audit.getObjValAs? String "locals").toOption == some "grouped" then
          `LeanExe.Optimization.OutputFormat.grouped else `LeanExe.Optimization.OutputFormat.canonical
      checkRecipe env mod `optimized src recipe fmt s!"{dir}/{name}.wasm"
    let names ← entries env src `optimized replay
    total := total + names.size
    let expected := #["file", "equivalent", "implements"] ++ names
    let actual ← IO.ofExcept <| audit.getObjValAs? (Array String) "proofs"
    unless actual.qsort (· < ·) == expected.qsort (· < ·) do
      let missing := expected.filter (!actual.contains ·)
      let extra := actual.filter (!expected.contains ·)
      throw <| IO.userError s!"{name}: expected {expected.size} proofs, got {actual.size}. \
        Missing {missing}, unexpected {extra}"
  match replay with
  | some mod => IO.println s!"{mod}: checked the file theorem and {total} named transfers"
  | none => IO.println s!"{dir}: {rows.size} file audits matched {total} named source theorems"
