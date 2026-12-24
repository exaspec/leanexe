module

public import Demos.ATC.ReopeningExport
public import LeanExe.Pipeline.FileBytes
public import LeanExe.Encoding.Correctness

@[expose] public section

namespace Demos.ATC.Reopening

open Wasm

file_theorems atcReopening compiled "../../build/verified/atcReopening.wasm" from compiled.bytes

set_option maxRecDepth 100000 in
/-- The file holds the bytes of the compiled module, which meets `Interface`, `Behavior`, and
`Series`. -/
theorem artifact :
    let bytes := binary_file% "../../build/verified/atcReopening.wasm"
    Encoding.encode compiled.module = .ok bytes ∧
    Encoding.decode bytes = .ok compiled.module ∧
    Encoding.Encodes compiled.module bytes ∧ Encoding.ValidBinary bytes ∧
    Interface compiled.module ∧ Behavior compiled.module ∧ Series compiled.module ∧
    Encoding.Represents (fun m => Interface m ∧ Behavior m ∧ Series m) bytes := by
  have enc := Encoding.encode_correct _ _ atcReopening_file
  exact ⟨atcReopening_file, atcReopening_file_decode, enc,
    Encoding.encode_valid _ _ compiled.validity atcReopening_file, interface, behavior, series,
    ⟨compiled.module, enc, interface, behavior, series⟩⟩

#print axioms artifact

end Demos.ATC.Reopening
