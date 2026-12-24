module

public import Demos.ATC.EquipmentExport
public import LeanExe.Pipeline.FileBytes
public import LeanExe.Encoding.Correctness

@[expose] public section

namespace Demos.ATC.Equipment

open Wasm

file_theorems atcEquipment compiled "../../build/verified/atcEquipment.wasm" from compiled.bytes

theorem artifact :
    let bytes := binary_file% "../../build/verified/atcEquipment.wasm"
    Encoding.encode compiled.module = .ok bytes ∧
    Encoding.decode bytes = .ok compiled.module ∧
    Encoding.Encodes compiled.module bytes ∧ Encoding.ValidBinary bytes ∧
    Interface compiled.module ∧ Behavior compiled.module ∧
    Encoding.Represents (fun m => Interface m ∧ Behavior m) bytes := by
  have enc := Encoding.encode_correct _ _ atcEquipment_file
  exact ⟨atcEquipment_file, atcEquipment_file_decode, enc, Encoding.encode_valid _ _ compiled.validity
    atcEquipment_file, interface, behavior, ⟨compiled.module, enc, interface, behavior⟩⟩

#print axioms artifact

end Demos.ATC.Equipment
