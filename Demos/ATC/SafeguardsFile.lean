module

public import Demos.ATC.SafeguardsExport
public import LeanExe.Pipeline.FileBytes
public import LeanExe.Encoding.Correctness

@[expose] public section

namespace Demos.ATC.Safeguards

open Wasm

file_theorems atcSafeguards compiled "../../build/verified/atcSafeguards.wasm" from compiled.bytes

theorem artifact :
    let bytes := binary_file% "../../build/verified/atcSafeguards.wasm"
    Encoding.encode compiled.module = .ok bytes ∧
    Encoding.decode bytes = .ok compiled.module ∧
    Encoding.Encodes compiled.module bytes ∧ Encoding.ValidBinary bytes ∧
    Interface compiled.module ∧ Behavior compiled.module ∧
    Encoding.Represents (fun m => Interface m ∧ Behavior m) bytes := by
  have enc := Encoding.encode_correct _ _ atcSafeguards_file
  exact ⟨atcSafeguards_file, atcSafeguards_file_decode, enc, Encoding.encode_valid _ _ compiled.validity
    atcSafeguards_file, interface, behavior, ⟨compiled.module, enc, interface, behavior⟩⟩

#print axioms artifact

end Demos.ATC.Safeguards
