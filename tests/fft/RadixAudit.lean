import TestSupport.ArtifactAudit

open Lean ArtifactAudit

def main (args : List String) : IO Unit := do
  let [name, path] := args
    | throw (IO.userError "expected MODULE PTX")
  initSearchPath (← findSysroot)
  let mod := name.toName
  let env ← importModules #[{module := mod}] {}
  checkBytes env mod `radix path
  let _ ← checkProof env mod `radix.encoded [`Library.Numerics.Fourier.Fft.Device.print_bytes]
  checkInstance env mod `radix.file `Library.Numerics.Fourier.Fft.Radix.verify
    #[mkConst `radix.bytes, mkConst `radix.encoded] [`radix.encoded]
  IO.println "Checked PTX bytes, parsing, each launch, the sequence, and the error bound"
