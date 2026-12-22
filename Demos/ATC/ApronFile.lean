module

public import Demos.ATC.ApronExport
public import LeanExe.Pipeline.FileBytes
public import LeanExe.Encoding.Correctness

@[expose] public section

namespace Demos.ATC.Apron

open Wasm

file_theorems atcApron compiled "../../build/verified/atcApron.wasm" from compiled.bytes

set_option maxRecDepth 100000 in
theorem artifact :
    let bytes := binary_file% "../../build/verified/atcApron.wasm"
    Encoding.encode compiled.module = .ok bytes ∧
    Encoding.decode bytes = .ok compiled.module ∧
    Encoding.Encodes compiled.module bytes ∧ Encoding.ValidBinary bytes ∧
    Interface compiled.module ∧ Behavior compiled.module ∧ Series compiled.module ∧
    Encoding.Represents (fun m => Interface m ∧ Behavior m ∧ Series m) bytes := by
  have enc := Encoding.encode_correct _ _ atcApron_file
  exact ⟨atcApron_file, atcApron_file_decode, enc, Encoding.encode_valid _ _ compiled.validity
    atcApron_file, interface, behavior, series,
    ⟨compiled.module, enc, interface, behavior, series⟩⟩

#print axioms artifact

end Demos.ATC.Apron
