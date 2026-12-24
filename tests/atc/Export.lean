import Lean
import LeanExport.Parse

open Lean

def main (args : List String) : IO Unit := do
  let path :: args := args | throw (IO.userError "Expected the export path")
  let (modules, rest) := args.span (· != "--")
  let targets := rest.drop 1
  if modules.isEmpty || targets.isEmpty then
    throw (IO.userError "Expected modules, --, and the theorem names")
  initSearchPath (← findSysroot)
  let env ← importModules (modules.toArray.map fun m => { module := m.toName }) {}
  let exported ← IO.FS.withFile path .read fun f => LeanExport.parseStream (.ofHandle f)
  for target in targets do
    let n := target.toName
    let some (.thmInfo source) := env.find? n
      | throw (IO.userError s!"Expected a theorem in the checked build: {n}")
    let some (.thmInfo proof) := exported.constMap[n]?
      | throw (IO.userError s!"Missing exported theorem: {n}")
    unless source.levelParams == proof.levelParams do
      throw (IO.userError s!"Universe parameters differ for {n}")
    let .ok true := Kernel.isDefEq env {} source.type proof.type
      | throw (IO.userError s!"Could not confirm the statement of {n}")
  IO.println s!"Requested statements matched in the export: {targets.length}."
