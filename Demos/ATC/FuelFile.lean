module

public import Demos.ATC.FuelExport
public import LeanExe.Pipeline.FileBytes
public import LeanExe.Encoding.Correctness

@[expose] public section

namespace Demos.ATC.Fuel

open Wasm

file_theorems atcFuel compiled "../../build/verified/atcFuel.wasm" from compiled.bytes

set_option maxRecDepth 100000 in
/-- The emitted file holds the encoding of the compiled module, decodes to it, and is a valid
binary, and that module meets `Interface`, `Behavior`, `Series`, and `Supervisors`. -/
theorem artifact :
    let bytes := binary_file% "../../build/verified/atcFuel.wasm"
    Encoding.encode compiled.module = .ok bytes ∧
    Encoding.decode bytes = .ok compiled.module ∧
    Encoding.Encodes compiled.module bytes ∧ Encoding.ValidBinary bytes ∧
    Interface compiled.module ∧ Behavior compiled.module ∧ Series compiled.module ∧
    Supervisors compiled.module ∧
    Encoding.Represents (fun m => Interface m ∧ Behavior m ∧ Series m ∧ Supervisors m) bytes := by
  have enc := Encoding.encode_correct _ _ atcFuel_file
  exact ⟨atcFuel_file, atcFuel_file_decode, enc,
    Encoding.encode_valid _ _ compiled.validity atcFuel_file, interface, behavior, series_calls,
    supervisors_calls, ⟨compiled.module, enc, interface, behavior, series_calls,
      supervisors_calls⟩⟩

#print axioms artifact

end Demos.ATC.Fuel
