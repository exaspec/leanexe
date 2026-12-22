module

public import Demos.ATC.PatternExport
public import LeanExe.Pipeline.FileBytes
public import LeanExe.Encoding.Correctness

@[expose] public section

namespace Demos.ATC.Pattern

open Wasm

file_theorems atcPattern compiled "../../build/verified/atcPattern.wasm" from compiled.bytes

theorem artifact :
    let bytes := binary_file% "../../build/verified/atcPattern.wasm"
    Encoding.encode compiled.module = .ok bytes ∧
    Encoding.decode bytes = .ok compiled.module ∧
    Encoding.Encodes compiled.module bytes ∧ Encoding.ValidBinary bytes ∧
    Interface compiled.module ∧ Behavior compiled.module ∧
    Encoding.Represents (fun m => Interface m ∧ Behavior m) bytes := by
  have enc := Encoding.encode_correct _ _ atcPattern_file
  exact ⟨atcPattern_file, atcPattern_file_decode, enc, Encoding.encode_valid _ _ compiled.validity
    atcPattern_file, interface, behavior, ⟨compiled.module, enc, interface, behavior⟩⟩

#print axioms artifact

end Demos.ATC.Pattern
