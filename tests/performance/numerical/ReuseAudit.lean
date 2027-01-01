import TestSupport.ArtifactAudit

open Lean ArtifactAudit

def main (args : List String) : IO Unit := do
  let [name, path] := args | throw (IO.userError "expected MODULE FILE")
  initSearchPath (← findSysroot)
  let mod := name.toName
  let env ← importModules #[{module := mod}] {}
  let src := `Performance.Numerical.reuse.module
  checkRecipe env mod `workspace src `aggressive `LeanExe.Optimization.OutputFormat.canonical path
  let valid ← checkProof env mod `workspace.validity [`workspace.same, `workspace.typed.validity]
  unless valid == mkApp (mkConst `Wasm.Encoding.Spec.Validity.Module) (mkConst `workspace.module) do
    throw (IO.userError "unexpected validity statement")
  let leaves ← checkProof env mod `workspace.leaves [`workspace.same]
  unless leaves == mkApp (mkConst `Performance.Numerical.Resident.Leaves) (mkConst `workspace.module) do
    throw (IO.userError "unexpected call graph statement")
  let depth ← checkProof env mod `workspace.depth
    [`workspace.same, `workspace.normBound, `workspace.linearBound, `Performance.sufficient]
  unless depth == mkApp (mkConst `Performance.Numerical.WorkspaceLimits) (mkConst `workspace.module) do
    throw (IO.userError "unexpected workspace fuel bounds")
  checkInstance env mod `workspace.sessions `Performance.Numerical.Resident.checked
    #[mkConst `workspace.module, mkConst `workspace.bytes, mkConst `workspace.file] [`workspace.file]
  let names ← entries env src `workspace (some mod)
  unless names.size == 4 do throw (IO.userError s!"expected 4 transfers, got {names.size}")
  IO.println "Checked reusable buffers, bytes, validity, O3, 4 transfers, fuel bounds, and both call graphs"
