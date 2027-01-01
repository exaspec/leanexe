import TestSupport.ArtifactAudit

open Lean ArtifactAudit

def main (args : List String) : IO Unit := do
  let [name, path, first] := args
    | throw (IO.userError "expected MODULE PTX GATHER")
  initSearchPath (← findSysroot)
  let mod := name.toName
  let env ← importModules #[{module := mod}] {}
  checkBytes env mod `radix path
  let _ ← checkProof env mod `radix.encoded [`Library.Numerics.Fourier.Fft.Device.print_bytes]
  checkInstance env mod `radix.file `Library.Numerics.Fourier.Fft.Radix.verify
    #[mkConst `radix.bytes, mkConst `radix.encoded] [`radix.encoded]
  checkBytes env mod `gather first
  let _ ← checkProof env mod `gather.encoded [`Library.Numerics.Fourier.Fft.Device.print_bytes]
  checkInstance env mod `gather.file `Library.Numerics.Fourier.Fft.Radix.Gather.verify
    #[mkConst `gather.bytes, mkConst `radix.bytes, mkConst `gather.encoded, mkConst `radix.encoded]
    [`gather.encoded, `radix.encoded]
  IO.println "Checked both PTX files, parsing, launches, both sequences, and the error bound"
