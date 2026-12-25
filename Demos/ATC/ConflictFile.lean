module

public import Demos.ATC.ConflictExport
public import LeanExe.Pipeline.FileBytes
public import LeanExe.Encoding.Correctness

@[expose] public section

namespace Demos.ATC.Conflict

open Wasm

file_theorems atcConflict compiled "../../build/verified/atcConflict.wasm" from compiled.bytes

theorem artifact :
    let bytes := binary_file% "../../build/verified/atcConflict.wasm"
    Encoding.encode compiled.module = .ok bytes ∧
    Encoding.decode bytes = .ok compiled.module ∧
    Encoding.Encodes compiled.module bytes ∧ Encoding.ValidBinary bytes ∧
    Interface compiled.module ∧ Behavior compiled.module ∧
    Encoding.Represents (fun m => Interface m ∧ Behavior m) bytes := by
  have enc := Encoding.encode_correct _ _ atcConflict_file
  exact ⟨atcConflict_file, atcConflict_file_decode, enc, Encoding.encode_valid _ _ compiled.validity
    atcConflict_file, interface, behavior, ⟨compiled.module, enc, interface, behavior⟩⟩

#print axioms artifact

end Demos.ATC.Conflict
