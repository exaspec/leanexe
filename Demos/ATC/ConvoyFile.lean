module

public import Demos.ATC.ConvoyExport
public import LeanExe.Pipeline.FileBytes
public import LeanExe.Encoding.Correctness

@[expose] public section

namespace Demos.ATC.Convoy.Words

open Wasm

file_theorems atcConvoy compiled "../../build/verified/atcConvoy.wasm" from compiled.bytes

set_option maxRecDepth 100000 in
/-- The file's bytes nest as deep as the file is long, so the kernel checks this statement under
the recursion limit that `file_theorems` sets for its own theorems. -/
theorem artifact :
    let bytes := binary_file% "../../build/verified/atcConvoy.wasm"
    Encoding.encode compiled.module = .ok bytes ∧
    Encoding.decode bytes = .ok compiled.module ∧
    Encoding.Encodes compiled.module bytes ∧ Encoding.ValidBinary bytes ∧
    Interface compiled.module ∧ Behavior compiled.module ∧ Series compiled.module ∧
    Encoding.Represents (fun m => Interface m ∧ Behavior m ∧ Series m) bytes := by
  have enc := Encoding.encode_correct _ _ atcConvoy_file
  exact ⟨atcConvoy_file, atcConvoy_file_decode, enc, Encoding.encode_valid _ _ compiled.validity
    atcConvoy_file, interface, behavior, series,
    ⟨compiled.module, enc, interface, behavior, series⟩⟩

#print axioms artifact

end Demos.ATC.Convoy.Words
