module

public import Demos.ATC.FleetExport
public import LeanExe.Pipeline.FileBytes
public import LeanExe.Encoding.Correctness

@[expose] public section

namespace Demos.ATC.Fleet

open Wasm

file_theorems atcFleet compiled "../../build/verified/atcFleet.wasm" from compiled.bytes

theorem artifact :
    let bytes := binary_file% "../../build/verified/atcFleet.wasm"
    Encoding.encode compiled.module = .ok bytes ∧
    Encoding.decode bytes = .ok compiled.module ∧
    Encoding.Encodes compiled.module bytes ∧ Encoding.ValidBinary bytes ∧
    Interface compiled.module ∧ Behavior compiled.module ∧
    Encoding.Represents (fun m => Interface m ∧ Behavior m) bytes := by
  have enc := Encoding.encode_correct _ _ atcFleet_file
  exact ⟨atcFleet_file, atcFleet_file_decode, enc, Encoding.encode_valid _ _ compiled.validity
    atcFleet_file, interface, behavior, ⟨compiled.module, enc, interface, behavior⟩⟩

#print axioms artifact

end Demos.ATC.Fleet
