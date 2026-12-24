module

public import Demos.ATC.SpecialExport
public import LeanExe.Pipeline.FileBytes
public import LeanExe.Encoding.Correctness

@[expose] public section

namespace Demos.ATC.Special

open Wasm

file_theorems atcSpecial compiled "../../build/verified/atcSpecial.wasm" from compiled.bytes

theorem artifact :
    let bytes := binary_file% "../../build/verified/atcSpecial.wasm"
    Encoding.encode compiled.module = .ok bytes ∧
    Encoding.decode bytes = .ok compiled.module ∧
    Encoding.Encodes compiled.module bytes ∧ Encoding.ValidBinary bytes ∧
    Interface compiled.module ∧ Behavior compiled.module ∧
    Encoding.Represents (fun m => Interface m ∧ Behavior m) bytes := by
  have enc := Encoding.encode_correct _ _ atcSpecial_file
  exact ⟨atcSpecial_file, atcSpecial_file_decode, enc, Encoding.encode_valid _ _ compiled.validity
    atcSpecial_file, interface, behavior, ⟨compiled.module, enc, interface, behavior⟩⟩

#print axioms artifact

end Demos.ATC.Special
