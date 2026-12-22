module

public import Demos.ATC.WildlifeExport
public import LeanExe.Pipeline.FileBytes
public import LeanExe.Encoding.Correctness

@[expose] public section

namespace Demos.ATC.Wildlife

open Wasm

file_theorems atcWildlife compiled "../../build/verified/atcWildlife.wasm" from compiled.bytes

set_option maxRecDepth 100000 in
/-- The emitted file holds the encoding of the compiled module, decodes to it, and is a valid
binary, and that module meets `Interface`, `Behavior`, `Series`, and `Tallies`. -/
theorem artifact :
    let bytes := binary_file% "../../build/verified/atcWildlife.wasm"
    Encoding.encode compiled.module = .ok bytes ∧
    Encoding.decode bytes = .ok compiled.module ∧
    Encoding.Encodes compiled.module bytes ∧ Encoding.ValidBinary bytes ∧
    Interface compiled.module ∧ Behavior compiled.module ∧ Series compiled.module ∧
    Tallies compiled.module ∧
    Encoding.Represents (fun m => Interface m ∧ Behavior m ∧ Series m ∧ Tallies m) bytes := by
  have enc := Encoding.encode_correct _ _ atcWildlife_file
  exact ⟨atcWildlife_file, atcWildlife_file_decode, enc,
    Encoding.encode_valid _ _ compiled.validity atcWildlife_file, interface, behavior,
    series_calls, tallies_calls, ⟨compiled.module, enc, interface, behavior, series_calls,
      tallies_calls⟩⟩

#print axioms artifact

end Demos.ATC.Wildlife
