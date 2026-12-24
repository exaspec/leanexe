module

public import Demos.ATC.MarkingExport
public import LeanExe.Pipeline.FileBytes
public import LeanExe.Encoding.Correctness

@[expose] public section

namespace Demos.ATC.Marking

open Wasm

file_theorems atcMarking compiled "../../build/verified/atcMarking.wasm" from compiled.bytes

set_option maxRecDepth 100000 in
/-- The file holds the bytes of the compiled module, which meets `Interface`, `Behavior`, and
`Series`. -/
theorem artifact :
    let bytes := binary_file% "../../build/verified/atcMarking.wasm"
    Encoding.encode compiled.module = .ok bytes ∧
    Encoding.decode bytes = .ok compiled.module ∧
    Encoding.Encodes compiled.module bytes ∧ Encoding.ValidBinary bytes ∧
    Interface compiled.module ∧ Behavior compiled.module ∧ Series compiled.module ∧
    Encoding.Represents (fun m => Interface m ∧ Behavior m ∧ Series m) bytes := by
  have enc := Encoding.encode_correct _ _ atcMarking_file
  exact ⟨atcMarking_file, atcMarking_file_decode, enc,
    Encoding.encode_valid _ _ compiled.validity atcMarking_file, interface, behavior, series,
    ⟨compiled.module, enc, interface, behavior, series⟩⟩

#print axioms artifact

end Demos.ATC.Marking
