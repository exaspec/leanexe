module

public import Demos.ATC.SpecialDutyExport
public import LeanExe.Pipeline.FileBytes
public import LeanExe.Encoding.Correctness

@[expose] public section

namespace Demos.ATC.SpecialDuty

open Wasm

file_theorems atcSpecialDuty compiled "../../build/verified/atcSpecialDuty.wasm" from compiled.bytes

set_option maxRecDepth 100000 in
/-- The file holds the bytes of the compiled module, which meets `Interface`, `Meaning`, and
`Series`. -/
theorem artifact :
    let bytes := binary_file% "../../build/verified/atcSpecialDuty.wasm"
    Encoding.encode compiled.module = .ok bytes ∧
    Encoding.decode bytes = .ok compiled.module ∧
    Encoding.Encodes compiled.module bytes ∧ Encoding.ValidBinary bytes ∧
    Interface compiled.module ∧ Meaning compiled.module ∧ Series compiled.module ∧
    Encoding.Represents (fun m => Interface m ∧ Meaning m ∧ Series m) bytes := by
  have enc := Encoding.encode_correct _ _ atcSpecialDuty_file
  exact ⟨atcSpecialDuty_file, atcSpecialDuty_file_decode, enc,
    Encoding.encode_valid _ _ compiled.validity atcSpecialDuty_file, interface, meaning, series,
    ⟨compiled.module, enc, interface, meaning, series⟩⟩

#print axioms artifact

end Demos.ATC.SpecialDuty
