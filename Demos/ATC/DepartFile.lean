module

public import Demos.ATC.DepartExport
public import LeanExe.Pipeline.FileBytes
public import LeanExe.Encoding.Correctness

@[expose] public section

namespace Demos.ATC.Depart

open Wasm

file_theorems atcDepart compiled "../../build/verified/atcDepart.wasm" from compiled.bytes

/-- The emitted file holds the encoding of the compiled module, decodes to it, and is a valid
binary, and that module meets `Interface`, `Behavior`, and `Series`. -/
theorem artifact :
    let bytes := binary_file% "../../build/verified/atcDepart.wasm"
    Encoding.encode compiled.module = .ok bytes ∧
    Encoding.decode bytes = .ok compiled.module ∧
    Encoding.Encodes compiled.module bytes ∧ Encoding.ValidBinary bytes ∧
    Interface compiled.module ∧ Behavior compiled.module ∧ Series compiled.module ∧
    Encoding.Represents (fun m => Interface m ∧ Behavior m ∧ Series m) bytes := by
  have enc := Encoding.encode_correct _ _ atcDepart_file
  exact ⟨atcDepart_file, atcDepart_file_decode, enc, Encoding.encode_valid _ _ compiled.validity
    atcDepart_file, interface, behavior, series_calls,
    ⟨compiled.module, enc, interface, behavior, series_calls⟩⟩

#print axioms artifact

end Demos.ATC.Depart
