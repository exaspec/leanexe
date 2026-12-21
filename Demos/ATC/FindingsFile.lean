module

public import Demos.ATC.FindingsExport
public import LeanExe.Pipeline.FileBytes
public import LeanExe.Encoding.Correctness

@[expose] public section

namespace Demos.ATC.Findings

open Wasm

file_theorems atcFindings compiled "../../build/verified/atcFindings.wasm" from compiled.bytes

theorem artifact :
    let bytes := binary_file% "../../build/verified/atcFindings.wasm"
    Encoding.encode compiled.module = .ok bytes ∧
    Encoding.decode bytes = .ok compiled.module ∧
    Encoding.Encodes compiled.module bytes ∧ Encoding.ValidBinary bytes ∧
    Interface compiled.module ∧ Behavior compiled.module ∧
    Encoding.Represents (fun m => Interface m ∧ Behavior m) bytes := by
  have enc := Encoding.encode_correct _ _ atcFindings_file
  exact ⟨atcFindings_file, atcFindings_file_decode, enc, Encoding.encode_valid _ _ compiled.validity
    atcFindings_file, interface, behavior, ⟨compiled.module, enc, interface, behavior⟩⟩

#print axioms artifact

end Demos.ATC.Findings
