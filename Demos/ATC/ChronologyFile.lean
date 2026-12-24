module

public import Demos.ATC.ChronologyExport
public import LeanExe.Pipeline.FileBytes
public import LeanExe.Encoding.Correctness

@[expose] public section

namespace Demos.ATC.Chronology

open Wasm

file_theorems atcChronology compiled "../../build/verified/atcChronology.wasm" from compiled.bytes

theorem artifact :
    let bytes := binary_file% "../../build/verified/atcChronology.wasm"
    Encoding.encode compiled.module = .ok bytes ∧
    Encoding.decode bytes = .ok compiled.module ∧
    Encoding.Encodes compiled.module bytes ∧ Encoding.ValidBinary bytes ∧
    Interface compiled.module ∧ Behavior compiled.module ∧
    Encoding.Represents (fun m => Interface m ∧ Behavior m) bytes := by
  have enc := Encoding.encode_correct _ _ atcChronology_file
  exact ⟨atcChronology_file, atcChronology_file_decode, enc, Encoding.encode_valid _ _ compiled.validity
    atcChronology_file, interface, behavior, ⟨compiled.module, enc, interface, behavior⟩⟩

#print axioms artifact

end Demos.ATC.Chronology
