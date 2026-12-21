module

public import Demos.ATC.ArrivalExport
public import LeanExe.Pipeline.FileBytes
public import LeanExe.Encoding.Correctness

@[expose] public section

namespace Demos.ATC.Arrival

open Wasm

file_theorems atcArrival compiled "../../build/verified/atcArrival.wasm" from compiled.bytes

theorem artifact :
    let bytes := binary_file% "../../build/verified/atcArrival.wasm"
    Encoding.encode compiled.module = .ok bytes ∧
    Encoding.decode bytes = .ok compiled.module ∧
    Encoding.Encodes compiled.module bytes ∧ Encoding.ValidBinary bytes ∧
    Interface compiled.module ∧ Behavior compiled.module ∧ Series compiled.module ∧
    Endings compiled.module ∧
    Encoding.Represents (fun m => Interface m ∧ Behavior m ∧ Series m ∧ Endings m) bytes := by
  have enc := Encoding.encode_correct _ _ atcArrival_file
  exact ⟨atcArrival_file, atcArrival_file_decode, enc, Encoding.encode_valid _ _ compiled.validity
    atcArrival_file, interface, behavior, series, endings,
    ⟨compiled.module, enc, interface, behavior, series, endings⟩⟩

#print axioms artifact

end Demos.ATC.Arrival
