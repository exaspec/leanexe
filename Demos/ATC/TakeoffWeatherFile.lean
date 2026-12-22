module

public import Demos.ATC.TakeoffWeatherExport
public import LeanExe.Pipeline.FileBytes
public import LeanExe.Encoding.Correctness

@[expose] public section

namespace Demos.ATC.TakeoffWeather.Words

open Wasm

file_theorems atcTakeoffWeather compiled "../../build/verified/atcTakeoffWeather.wasm" from compiled.bytes

set_option maxRecDepth 100000 in
/-- The file's bytes nest as deep as the file is long, so the kernel checks this statement under
the recursion limit that `file_theorems` sets for its own theorems. -/
theorem artifact :
    let bytes := binary_file% "../../build/verified/atcTakeoffWeather.wasm"
    Encoding.encode compiled.module = .ok bytes ∧
    Encoding.decode bytes = .ok compiled.module ∧
    Encoding.Encodes compiled.module bytes ∧ Encoding.ValidBinary bytes ∧
    Interface compiled.module ∧ Behavior compiled.module ∧
    Encoding.Represents (fun m => Interface m ∧ Behavior m) bytes := by
  have enc := Encoding.encode_correct _ _ atcTakeoffWeather_file
  exact ⟨atcTakeoffWeather_file, atcTakeoffWeather_file_decode, enc, Encoding.encode_valid _ _
    compiled.validity atcTakeoffWeather_file, interface, behavior,
    ⟨compiled.module, enc, interface, behavior⟩⟩

#print axioms artifact

end Demos.ATC.TakeoffWeather.Words
