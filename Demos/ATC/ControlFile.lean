module

public import Demos.ATC.ControlExport
public import LeanExe.Pipeline.FileBytes
public import LeanExe.Encoding.Correctness

@[expose] public section

namespace Demos.ATC.Control

open Wasm

file_theorems atcControl compiled "../../build/verified/atcControl.wasm" from compiled.bytes

theorem artifact :
    let bytes := binary_file% "../../build/verified/atcControl.wasm"
    Encoding.encode compiled.module = .ok bytes ∧
    Encoding.decode bytes = .ok compiled.module ∧
    Encoding.Encodes compiled.module bytes ∧ Encoding.ValidBinary bytes ∧
    Interface compiled.module ∧ Behavior compiled.module ∧
    Encoding.Represents (fun m => Interface m ∧ Behavior m) bytes := by
  have enc := Encoding.encode_correct _ _ atcControl_file
  exact ⟨atcControl_file, atcControl_file_decode, enc, Encoding.encode_valid _ _ compiled.validity
    atcControl_file, interface, behavior, ⟨compiled.module, enc, interface, behavior⟩⟩

#print axioms artifact

end Demos.ATC.Control
