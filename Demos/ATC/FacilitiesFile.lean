module

public import Demos.ATC.FacilitiesExport
public import LeanExe.Pipeline.FileBytes
public import LeanExe.Encoding.Correctness

@[expose] public section

namespace Demos.ATC.Facilities

open Wasm

file_theorems atcFacilities compiled "../../build/verified/atcFacilities.wasm" from compiled.bytes

theorem artifact :
    let bytes := binary_file% "../../build/verified/atcFacilities.wasm"
    Encoding.encode compiled.module = .ok bytes ∧
    Encoding.decode bytes = .ok compiled.module ∧
    Encoding.Encodes compiled.module bytes ∧ Encoding.ValidBinary bytes ∧
    Interface compiled.module ∧ Behavior compiled.module ∧
    Encoding.Represents (fun m => Interface m ∧ Behavior m) bytes := by
  have enc := Encoding.encode_correct _ _ atcFacilities_file
  exact ⟨atcFacilities_file, atcFacilities_file_decode, enc, Encoding.encode_valid _ _ compiled.validity
    atcFacilities_file, interface, behavior, ⟨compiled.module, enc, interface, behavior⟩⟩

#print axioms artifact

end Demos.ATC.Facilities
