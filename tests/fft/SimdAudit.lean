import TestSupport.ArtifactAudit

open Lean ArtifactAudit

private def checkPair (env : Environment) (mod ns code : Name) (path : String) : IO Unit := do
  checkBytes env mod ns path
  let valid ← checkProof env mod (ns ++ `validity) []
  unless valid == mkApp (mkConst `Wasm.Encoding.Spec.Validity.Module) (mkConst ns) do
    throw (IO.userError s!"{ns} has an unexpected validity statement")
  let file ← checkProof env mod (ns ++ `file)
    [`FftVector.verify, code, ns ++ `encoded, ns ++ `validity]
  unless file == mkApp (mkConst `FftVector.VerifiedPair) (mkConst (ns ++ `bytes)) do
    throw (IO.userError s!"{ns} has an unexpected file statement")

def main (args : List String) : IO Unit := do
  let [name, paired, scalar, baseline] := args
    | throw (IO.userError "expected MODULE PAIRED SCALAR O3")
  initSearchPath (← findSysroot)
  let mod := name.toName
  let env ← importModules #[{module := mod}] {}
  checkPair env mod `FftVector.paired `FftVector.pairCode paired
  checkPair env mod `FftVector.scalar `FftVector.scalarCode scalar
  let fmt := `LeanExe.Optimization.OutputFormat.canonical
  checkRecipe env mod `o3 `Library.Numerics.Fourier.Fft.compiled.module `aggressive fmt baseline
  let valid ← checkProof env mod `o3.validity []
  unless valid == mkApp (mkConst `Wasm.Encoding.Spec.Validity.Module) (mkConst `o3.module) do
    throw (IO.userError "o3 has an unexpected validity statement")
  checkInstance env mod `o3.calls `FftBench.Parallel.partitioned
    #[mkConst `o3.module, mkConst `o3.bytes, mkConst fmt, mkConst `o3.file] [`o3.file]
  IO.println "Checked the paired and scalar files and the O3 batch proof"
