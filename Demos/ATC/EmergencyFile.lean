module

public import Demos.ATC.EmergencyExport
public import LeanExe.Pipeline.FileBytes
public import LeanExe.Encoding.Correctness

@[expose] public section

namespace Demos.ATC.Emergency

open Wasm

file_theorems atcEmergency compiled "../../build/verified/atcEmergency.wasm" from compiled.bytes

theorem artifact :
    let bytes := binary_file% "../../build/verified/atcEmergency.wasm"
    Encoding.encode compiled.module = .ok bytes ∧
    Encoding.decode bytes = .ok compiled.module ∧
    Encoding.Encodes compiled.module bytes ∧ Encoding.ValidBinary bytes ∧
    Interface compiled.module ∧ Behavior compiled.module ∧
    Encoding.Represents (fun m => Interface m ∧ Behavior m) bytes := by
  have enc := Encoding.encode_correct _ _ atcEmergency_file
  exact ⟨atcEmergency_file, atcEmergency_file_decode, enc, Encoding.encode_valid _ _ compiled.validity
    atcEmergency_file, interface, behavior, ⟨compiled.module, enc, interface, behavior⟩⟩

#print axioms artifact

end Demos.ATC.Emergency
