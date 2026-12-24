module

public import Demos.ATC.OutageExport
public import LeanExe.Pipeline.FileBytes
public import LeanExe.Encoding.Correctness

@[expose] public section

namespace Demos.ATC.Outage.Words

open Wasm

file_theorems atcOutage compiled "../../build/verified/atcOutage.wasm" from compiled.bytes

set_option maxRecDepth 100000 in
/-- The file's bytes nest as deep as the file is long, so the kernel checks this statement under
the recursion limit that `file_theorems` sets for its own theorems. -/
theorem artifact :
    let bytes := binary_file% "../../build/verified/atcOutage.wasm"
    Encoding.encode compiled.module = .ok bytes ∧
    Encoding.decode bytes = .ok compiled.module ∧
    Encoding.Encodes compiled.module bytes ∧ Encoding.ValidBinary bytes ∧
    Interface compiled.module ∧ Behavior compiled.module ∧ Series compiled.module ∧
    Encoding.Represents (fun m => Interface m ∧ Behavior m ∧ Series m) bytes := by
  have enc := Encoding.encode_correct _ _ atcOutage_file
  exact ⟨atcOutage_file, atcOutage_file_decode, enc, Encoding.encode_valid _ _ compiled.validity
    atcOutage_file, interface, behavior, series,
    ⟨compiled.module, enc, interface, behavior, series⟩⟩

#print axioms artifact

set_option maxRecDepth 100000 in
theorem joint_file :
    let bytes := binary_file% "../../build/verified/atcOutage.wasm"
    Encoding.Represents
      (fun m => Interface m ∧ Series m ∧ Joint Demos.ATC.Rescue.Words.compiled.module m) bytes :=
  ⟨compiled.module, Encoding.encode_correct _ _ atcOutage_file, interface, series, joint_calls⟩

#print axioms joint_file

end Demos.ATC.Outage.Words
