module

public import Demos.ATC.AirspaceExport
public import LeanExe.Pipeline.FileBytes
public import LeanExe.Encoding.Correctness

@[expose] public section

namespace Demos.ATC.Airspace

open Wasm

file_theorems atcAirspace compiled "../../build/verified/atcAirspace.wasm" from compiled.bytes

theorem artifact :
    let bytes := binary_file% "../../build/verified/atcAirspace.wasm"
    Encoding.encode compiled.module = .ok bytes ∧
    Encoding.decode bytes = .ok compiled.module ∧
    Encoding.Encodes compiled.module bytes ∧ Encoding.ValidBinary bytes ∧
    Interface compiled.module ∧ Behavior compiled.module ∧
    Encoding.Represents (fun m => Interface m ∧ Behavior m) bytes := by
  have enc := Encoding.encode_correct _ _ atcAirspace_file
  exact ⟨atcAirspace_file, atcAirspace_file_decode, enc, Encoding.encode_valid _ _ compiled.validity
    atcAirspace_file, interface, behavior, ⟨compiled.module, enc, interface, behavior⟩⟩

#print axioms artifact

end Demos.ATC.Airspace
