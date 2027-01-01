import TestSupport.ArtifactAudit

open Lean ArtifactAudit

private def checkFft (env : Environment) (mod ns code proof spec : Name) (path : String) : IO Unit := do
  checkBytes env mod ns path
  let valid ← checkProof env mod (ns ++ `validity) []
  unless valid == mkApp (mkConst `Wasm.Encoding.Spec.Validity.Module) (mkConst ns) do
    throw (IO.userError s!"{ns} has an unexpected validity statement")
  let file ← checkProof env mod (ns ++ `file)
    [proof, code, ns ++ `encoded, ns ++ `validity]
  unless file == mkApp (mkConst spec) (mkConst (ns ++ `bytes)) do
    throw (IO.userError s!"{ns} has an unexpected file statement")

def main (args : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  if let [name, vector, scalar] := args then
    let mod := name.toName
    let env ← importModules #[{module := mod}] {}
    checkFft env mod `FftVector.Single.vector `FftVector.Single.vectorStages
      `FftVector.Single.verify `FftVector.Single.VerifiedFile vector
    checkFft env mod `FftVector.Single.scalar `FftVector.Single.scalarStages
      `FftVector.Single.verify `FftVector.Single.VerifiedFile scalar
    IO.println "Checked both single-transform files"
    return
  let [name, paired, scalar, baseline] := args
    | throw (IO.userError "expected MODULE PAIRED SCALAR O3 or MODULE SINGLE SINGLE-SCALAR")
  let mod := name.toName
  let env ← importModules #[{module := mod}] {}
  checkFft env mod `FftVector.paired `FftVector.pairCode
    `FftVector.verify `FftVector.VerifiedPair paired
  checkFft env mod `FftVector.scalar `FftVector.scalarCode
    `FftVector.verify `FftVector.VerifiedPair scalar
  let fmt := `LeanExe.Optimization.OutputFormat.canonical
  checkRecipe env mod `o3 `Library.Numerics.Fourier.Fft.compiled.module `aggressive fmt baseline
  let valid ← checkProof env mod `o3.validity []
  unless valid == mkApp (mkConst `Wasm.Encoding.Spec.Validity.Module) (mkConst `o3.module) do
    throw (IO.userError "o3 has an unexpected validity statement")
  checkInstance env mod `o3.calls `FftBench.Parallel.partitioned
    #[mkConst `o3.module, mkConst `o3.bytes, mkConst fmt, mkConst `o3.file] [`o3.file]
  IO.println "Checked the paired and scalar files and the O3 batch proof"
