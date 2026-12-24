module

public import Demos.ATC.LineupExport
public import LeanExe.Pipeline.FileBytes
public import LeanExe.Encoding.Correctness

@[expose] public section

namespace Demos.ATC.Lineup

open Wasm

file_theorems atcLineup compiled "../../build/verified/atcLineup.wasm" from compiled.bytes

theorem artifact :
    let bytes := binary_file% "../../build/verified/atcLineup.wasm"
    Encoding.encode compiled.module = .ok bytes ∧
    Encoding.decode bytes = .ok compiled.module ∧
    Encoding.Encodes compiled.module bytes ∧ Encoding.ValidBinary bytes ∧
    Interface compiled.module ∧ Behavior compiled.module ∧
    Encoding.Represents (fun m => Interface m ∧ Behavior m) bytes := by
  have enc := Encoding.encode_correct _ _ atcLineup_file
  exact ⟨atcLineup_file, atcLineup_file_decode, enc, Encoding.encode_valid _ _ compiled.validity
    atcLineup_file, interface, behavior, ⟨compiled.module, enc, interface, behavior⟩⟩

#print axioms artifact

end Demos.ATC.Lineup
