module

public import Demos.ATC.ServiceExport
public import LeanExe.Pipeline.FileBytes
public import LeanExe.Encoding.Correctness

@[expose] public section

namespace Demos.ATC.Service

open Wasm

file_theorems atcService compiled "../../build/verified/atcService.wasm" from compiled.bytes

theorem artifact :
    let bytes := binary_file% "../../build/verified/atcService.wasm"
    Encoding.encode compiled.module = .ok bytes ∧
    Encoding.decode bytes = .ok compiled.module ∧
    Encoding.Encodes compiled.module bytes ∧ Encoding.ValidBinary bytes ∧
    Interface compiled.module ∧ Behavior compiled.module ∧
    Encoding.Represents (fun m => Interface m ∧ Behavior m) bytes := by
  have enc := Encoding.encode_correct _ _ atcService_file
  exact ⟨atcService_file, atcService_file_decode, enc, Encoding.encode_valid _ _ compiled.validity
    atcService_file, interface, behavior, ⟨compiled.module, enc, interface, behavior⟩⟩

#print axioms artifact

end Demos.ATC.Service
