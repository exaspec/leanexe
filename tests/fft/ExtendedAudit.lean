import TestSupport.ArtifactAudit

open Lean ArtifactAudit

private def expected : String → Option (Name × List Name)
  | "Plans" => some (`Extended.compiled.module,
      [`Extended.runs,
       `Extended.accurate,
       `Held.session,
       `Extended.groupedDirect,
       `Held.planDirect])
  | "Real" => some (`Extended.packed.module,
      [`Extended.realRuns,
       `Extended.restoreRuns,
       `Extended.realRoundtrip,
       `Extended.realDirect])
  | "Rectangle" => some (`Extended.axes.module,
      [`Extended.rectangleRuns,
       `Extended.rectangleCorrect,
       `Extended.inverseAccurate,
       `Extended.rectangleDirect])
  | "General" => some (`Extended.dual.module,
      [`Extended.General.arbitrary,
       `Extended.General.mixed,
       `Extended.General.blue_accuracy,
       `Extended.General.mixed_accuracy,
       `Extended.General.blue_roundtrip,
       `Extended.General.mixed_roundtrip,
       `Extended.General.blue_direct,
       `Extended.General.mixed_direct])
  | _ => none

def main (args : List String) : IO Unit := do
  let [name, group, path] := args
    | throw (IO.userError "expected MODULE GROUP WASM")
  let some (source, proofs) := expected group
    | throw (IO.userError s!"unknown FFT group {group}")
  initSearchPath (← findSysroot)
  let mod := name.toName
  let env ← importModules #[{module := mod}] {}
  let root := `Library.Numerics.Fourier.Fft
  let fmt := `LeanExe.Optimization.OutputFormat.canonical
  checkRecipe env mod `o3 (root ++ source) `aggressive fmt path
  let valid ← checkProof env mod `o3.validity []
  unless valid == mkApp (mkConst `Wasm.Encoding.Spec.Validity.Module) (mkConst `o3.module) do
    throw (IO.userError "unexpected validity statement")
  for proof in proofs do
    let .str _ label := proof | throw (IO.userError s!"unexpected name {proof}")
    checkInstance env mod (.str `o3 label) (root ++ proof)
      #[mkConst `o3.module, mkConst `o3.bytes, mkConst fmt, mkConst `o3.file] [`o3.file]
  let count := (← entries env (root ++ source) `o3 (some mod)).size
  IO.println s!"Checked {group} bytes, O3 recipe, validity, {count} transfers, and {proofs.length} file statements"
