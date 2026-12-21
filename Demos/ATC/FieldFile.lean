module

public import Demos.ATC.FieldExport
public import LeanExe.Pipeline.FileBytes
public import LeanExe.Encoding.Correctness

@[expose] public section

namespace Demos.ATC.Field

open Wasm

file_theorems atcField compiled "../../build/verified/atcField.wasm" from compiled.bytes

theorem artifact :
    let bytes := binary_file% "../../build/verified/atcField.wasm"
    Encoding.encode compiled.module = .ok bytes ∧
    Encoding.decode bytes = .ok compiled.module ∧
    Encoding.Encodes compiled.module bytes ∧ Encoding.ValidBinary bytes ∧
    Interface compiled.module ∧ Behavior compiled.module ∧
    Encoding.Represents (fun m => Interface m ∧ Behavior m) bytes := by
  have enc := Encoding.encode_correct _ _ atcField_file
  exact ⟨atcField_file, atcField_file_decode, enc, Encoding.encode_valid _ _ compiled.validity
    atcField_file, interface, behavior, ⟨compiled.module, enc, interface, behavior⟩⟩

#print axioms artifact

end Demos.ATC.Field
