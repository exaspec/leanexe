import TestSupport.ArtifactAudit

open Lean ArtifactAudit

def main (args : List String) : IO Unit := do
  let [name, wgsl, ptx] := args
    | throw (IO.userError "expected MODULE WGSL PTX")
  initSearchPath (← findSysroot)
  let mod := name.toName
  let env ← importModules #[{module := mod}] {}
  let root := `Library.Numerics.Fourier.Fft.Device
  for (ns, lemma, path) in [(`web, `web_file, wgsl), (`ptx, `ptx_file, ptx)] do
    checkBytes env mod ns path
    let _ ← checkProof env mod (ns ++ `encoded) [root ++ `print_bytes]
    checkInstance env mod (ns ++ `file) (root ++ lemma)
      #[mkConst (ns ++ `bytes), mkConst (ns ++ `encoded)] [ns ++ `encoded]
  IO.println "Checked WGSL and PTX bytes, parsing, and execution statements"
