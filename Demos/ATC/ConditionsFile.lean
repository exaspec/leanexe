module

public import Demos.ATC.ConditionsExport
public import LeanExe.Pipeline.FileBytes
public import LeanExe.Encoding.Correctness

@[expose] public section

namespace Demos.ATC.Conditions

open Wasm

file_theorems atcConditions compiled "../../build/verified/atcConditions.wasm" from compiled.bytes

theorem artifact :
    let bytes := binary_file% "../../build/verified/atcConditions.wasm"
    Encoding.encode compiled.module = .ok bytes ∧
    Encoding.decode bytes = .ok compiled.module ∧
    Encoding.Encodes compiled.module bytes ∧ Encoding.ValidBinary bytes ∧
    Interface compiled.module ∧ Behavior compiled.module ∧ Series compiled.module ∧
    Encoding.Represents (fun m => Interface m ∧ Behavior m ∧ Series m) bytes := by
  have enc := Encoding.encode_correct _ _ atcConditions_file
  exact ⟨atcConditions_file, atcConditions_file_decode, enc,
    Encoding.encode_valid _ _ compiled.validity atcConditions_file, interface, behavior, series,
    ⟨compiled.module, enc, interface, behavior, series⟩⟩

#print axioms artifact

end Demos.ATC.Conditions
