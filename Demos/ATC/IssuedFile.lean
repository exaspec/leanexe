module

public import Demos.ATC.IssuedExport
public import LeanExe.Pipeline.FileBytes
public import LeanExe.Encoding.Correctness

@[expose] public section

namespace Demos.ATC.Issued

open Wasm

file_theorems atcIssued compiled "../../build/verified/atcIssued.wasm" from compiled.bytes

theorem artifact :
    let bytes := binary_file% "../../build/verified/atcIssued.wasm"
    Encoding.encode compiled.module = .ok bytes ∧
    Encoding.decode bytes = .ok compiled.module ∧
    Encoding.Encodes compiled.module bytes ∧ Encoding.ValidBinary bytes ∧
    Interface compiled.module ∧ Behavior compiled.module ∧ Series compiled.module ∧
    Encoding.Represents (fun m => Interface m ∧ Behavior m ∧ Series m) bytes := by
  have enc := Encoding.encode_correct _ _ atcIssued_file
  exact ⟨atcIssued_file, atcIssued_file_decode, enc, Encoding.encode_valid _ _ compiled.validity
    atcIssued_file, interface, behavior, series, ⟨compiled.module, enc, interface, behavior, series⟩⟩

#print axioms artifact

end Demos.ATC.Issued
