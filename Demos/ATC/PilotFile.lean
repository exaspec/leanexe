module

public import Demos.ATC.PilotExport
public import LeanExe.Pipeline.FileBytes
public import LeanExe.Encoding.Correctness

@[expose] public section

namespace Demos.ATC.Pilot

open Wasm

file_theorems atcPilot compiled "../../build/verified/atcPilot.wasm" from compiled.bytes

theorem artifact :
    let bytes := binary_file% "../../build/verified/atcPilot.wasm"
    Encoding.encode compiled.module = .ok bytes ∧
    Encoding.decode bytes = .ok compiled.module ∧
    Encoding.Encodes compiled.module bytes ∧ Encoding.ValidBinary bytes ∧
    Interface compiled.module ∧ Behavior compiled.module ∧
    Encoding.Represents (fun m => Interface m ∧ Behavior m) bytes := by
  have enc := Encoding.encode_correct _ _ atcPilot_file
  exact ⟨atcPilot_file, atcPilot_file_decode, enc, Encoding.encode_valid _ _ compiled.validity
    atcPilot_file, interface, behavior, ⟨compiled.module, enc, interface, behavior⟩⟩

#print axioms artifact

end Demos.ATC.Pilot
