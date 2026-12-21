module

public import Demos.ATC.InstructionExport
public import LeanExe.Pipeline.FileBytes
public import LeanExe.Encoding.Correctness

@[expose] public section

namespace Demos.ATC.Instruction

open Wasm

file_theorems atcInstruction compiled "../../build/verified/atcInstruction.wasm" from compiled.bytes

theorem artifact :
    let bytes := binary_file% "../../build/verified/atcInstruction.wasm"
    Encoding.encode compiled.module = .ok bytes ∧
    Encoding.decode bytes = .ok compiled.module ∧
    Encoding.Encodes compiled.module bytes ∧ Encoding.ValidBinary bytes ∧
    Interface compiled.module ∧ Behavior compiled.module ∧
    Encoding.Represents (fun m => Interface m ∧ Behavior m) bytes := by
  have enc := Encoding.encode_correct _ _ atcInstruction_file
  exact ⟨atcInstruction_file, atcInstruction_file_decode, enc, Encoding.encode_valid _ _ compiled.validity
    atcInstruction_file, interface, behavior, ⟨compiled.module, enc, interface, behavior⟩⟩

#print axioms artifact

end Demos.ATC.Instruction
