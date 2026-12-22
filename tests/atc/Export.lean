import Lean
import LeanExport.Parse

open Lean

def main (args : List String) : IO Unit := do
  let path :: targets := args | throw (IO.userError "Expected the export and theorem names")
  if targets.isEmpty then throw (IO.userError "No theorems selected")
  initSearchPath (← findSysroot)
  let env ← importModules #[{ module := `Demos.ATC.Axioms }] {}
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
  IO.println s!"The export contains all {targets.length} requested theorems with matching statements."
