module

public import Demos.ATC.OperatorExport
public import LeanExe.Pipeline.FileBytes
public import LeanExe.Encoding.Correctness

@[expose] public section

namespace Demos.ATC.Operator

open Wasm

file_theorems atcOperator compiled "../../build/verified/atcOperator.wasm" from compiled.bytes

theorem artifact :
    let bytes := binary_file% "../../build/verified/atcOperator.wasm"
    Encoding.encode compiled.module = .ok bytes ∧
    Encoding.decode bytes = .ok compiled.module ∧
    Encoding.Encodes compiled.module bytes ∧ Encoding.ValidBinary bytes ∧
    Interface compiled.module ∧ Behavior compiled.module ∧
    Encoding.Represents (fun m => Interface m ∧ Behavior m) bytes := by
  have enc := Encoding.encode_correct _ _ atcOperator_file
  exact ⟨atcOperator_file, atcOperator_file_decode, enc, Encoding.encode_valid _ _ compiled.validity
    atcOperator_file, interface, behavior, ⟨compiled.module, enc, interface, behavior⟩⟩

#print axioms artifact

end Demos.ATC.Operator
