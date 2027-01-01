import TestSupport.ArtifactAudit

open Lean ArtifactAudit

private def check (env : Environment) (mod ns src batches retained : Name) (path : String) : IO Unit := do
  let fmt := `LeanExe.Optimization.OutputFormat.canonical
  checkRecipe env mod ns src `aggressive fmt path
  let valid ← checkProof env mod (ns ++ `validity) [ns ++ `same, ns ++ `typed.validity]
  unless valid == mkApp (mkConst `Wasm.Encoding.Spec.Validity.Module) (mkConst (ns ++ `module)) do
    throw (IO.userError s!"{ns} has an unexpected validity statement")
  let oversized ← checkProof env mod (ns ++ `oversize)
    [ns ++ `same, `Performance.Numerical.prefixTrap]
  unless oversized == mkApp (mkConst `Performance.Numerical.Oversize) (mkConst (ns ++ `module)) do
    throw (IO.userError s!"{ns} has an unexpected width check")
  let depth ← checkProof env mod (ns ++ `depth) [ns ++ `same, ns ++ `equivalent, ns ++ `normBound,
    ns ++ `linearBound, `Performance.Depth.Alloc.bound, `Performance.sufficient]
  let bound := if ns == `o3 then `Performance.Numerical.OriginalLimits else `Performance.Numerical.SharedLimits
  unless depth == mkApp (mkConst bound) (mkConst (ns ++ `module)) do
    throw (IO.userError s!"{ns} has unexpected fuel bounds")
  checkInstance env mod (ns ++ `batches) batches
    #[mkConst (ns ++ `module), mkConst (ns ++ `bytes), mkConst (ns ++ `file)] [ns ++ `file]
  checkInstance env mod (ns ++ `retained) retained
    #[mkConst (ns ++ `module), mkConst (ns ++ `bytes), mkConst (ns ++ `file)] [ns ++ `file]
  let names ← entries env src ns (some mod)
  unless names.size == 26 do throw (IO.userError s!"{ns} expected 26 transfers, got {names.size}")
  IO.println s!"Checked {ns} bytes, validity, O3, {names.size} transfers, fuel bounds, and fresh and resident calls"

def main (args : List String) : IO Unit := do
  let [name, original, shared] := args
    | throw (IO.userError "expected MODULE ORIGINAL SHARED")
  initSearchPath (← findSysroot)
  let mod := name.toName
  let env ← importModules #[{module := mod}] {}
  check env mod `o3 `Demos.Gpt32.Verified.compiled.module
    `Performance.Numerical.originalBatches `Performance.Numerical.originalRetained original
  check env mod `shared `Performance.Numerical.compiled.module
    `Performance.Numerical.sharedBatches `Performance.Numerical.sharedRetained shared
  checkInstance env mod `checkedFiles `Performance.Numerical.checked
    #[mkConst `o3.bytes, mkConst `shared.bytes, mkConst `o3.file, mkConst `shared.file]
    [`o3.file, `shared.file]
  let _ ← checkProof env mod `changedFunctions [`o3.same, `shared.same]
  let _ ← checkProof env mod `onlyEdits []
  IO.println "Checked the shared source results, heap bounds, and changes to functions 4 and 5"
