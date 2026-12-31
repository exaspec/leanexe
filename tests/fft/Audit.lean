import TestSupport.ArtifactAudit

open Lean ArtifactAudit

private def audit (env : Environment) (mod ns recipe : Name) (path : String) : IO Unit := do
  let src := `Library.Numerics.Fourier.Fft.compiled.module
  let fmt := `LeanExe.Optimization.OutputFormat.canonical
  checkRecipe env mod ns src recipe fmt path
  let dst := mkConst (ns ++ `module)
  let valid ← checkProof env mod (ns ++ `validity) []
  unless valid == mkApp (mkConst `Wasm.Encoding.Spec.Validity.Module) dst do
    throw (IO.userError s!"{ns} has an unexpected validity statement")
  let file := ns ++ `file
  let args := #[dst, mkConst (ns ++ `bytes), mkConst fmt, mkConst file]
  for (label, proof) in [(`batches, `FftBench.runs), (`precision, `FftBench.Precision.holds),
      (`roundtrip, `FftBench.Roundtrip.holds)] do
    checkInstance env mod (ns ++ label) proof args [file]
  let count := (← entries env src ns (some mod)).size
  IO.println s!"Checked {ns} bytes, recipe, validity, {count} named transfers, calls, precision, and round trips"

def main (args : List String) : IO Unit := do
  let [name, canonical, o3, runtime] := args
    | throw (IO.userError "expected MODULE CANONICAL O3 RUNTIME")
  initSearchPath (← findSysroot)
  let mod := name.toName
  let env ← importModules #[{module := mod}] {}
  audit env mod `canonical `original canonical
  audit env mod `o3 `aggressive o3
  audit env mod `optimized `runtime runtime
