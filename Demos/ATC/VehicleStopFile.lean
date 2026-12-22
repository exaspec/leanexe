module

public import Demos.ATC.VehicleStopExport
public import LeanExe.Pipeline.FileBytes
public import LeanExe.Encoding.Correctness

@[expose] public section

namespace Demos.ATC.VehicleStop.Words

open Wasm

file_theorems atcVehicleStop compiled "../../build/verified/atcVehicleStop.wasm" from compiled.bytes

theorem artifact :
    let bytes := binary_file% "../../build/verified/atcVehicleStop.wasm"
    Encoding.encode compiled.module = .ok bytes ∧
    Encoding.decode bytes = .ok compiled.module ∧
    Encoding.Encodes compiled.module bytes ∧ Encoding.ValidBinary bytes ∧
    Interface compiled.module ∧ Behavior compiled.module ∧ Series compiled.module ∧
    Encoding.Represents (fun m => Interface m ∧ Behavior m ∧ Series m) bytes := by
  have enc := Encoding.encode_correct _ _ atcVehicleStop_file
  exact ⟨atcVehicleStop_file, atcVehicleStop_file_decode, enc,
    Encoding.encode_valid _ _ compiled.validity atcVehicleStop_file, interface, behavior, series,
    ⟨compiled.module, enc, interface, behavior, series⟩⟩

#print axioms artifact

end Demos.ATC.VehicleStop.Words
