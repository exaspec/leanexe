module

public import Demos.ATC.LaneExport
public import LeanExe.Pipeline.FileBytes
public import LeanExe.Encoding.Correctness

@[expose] public section

namespace Demos.ATC.Lane

open Wasm

file_theorems atcLane compiled "../../build/verified/atcLane.wasm" from compiled.bytes

theorem artifact :
    let bytes := binary_file% "../../build/verified/atcLane.wasm"
    Encoding.encode compiled.module = .ok bytes ∧
    Encoding.decode bytes = .ok compiled.module ∧
    Encoding.Encodes compiled.module bytes ∧ Encoding.ValidBinary bytes ∧
    Interface compiled.module ∧ Behavior compiled.module ∧ Series compiled.module ∧
    Progress compiled.module ∧
    Encoding.Represents
      (fun m => Interface m ∧ Behavior m ∧ Series m ∧ Progress m) bytes := by
  have enc := Encoding.encode_correct _ _ atcLane_file
  exact ⟨atcLane_file, atcLane_file_decode, enc, Encoding.encode_valid _ _ compiled.validity
    atcLane_file, interface, behavior, series, progress,
    ⟨compiled.module, enc, interface, behavior, series, progress⟩⟩

#print axioms artifact

end Demos.ATC.Lane
