module

public import Demos.ATC.TaxiExport
public import LeanExe.Pipeline.FileBytes
public import LeanExe.Encoding.Correctness

@[expose] public section

namespace Demos.ATC.Taxi

open Wasm

file_theorems atcTaxi compiled "../../build/verified/atcTaxi.wasm" from compiled.bytes

theorem artifact :
    let bytes := binary_file% "../../build/verified/atcTaxi.wasm"
    Encoding.encode compiled.module = .ok bytes ∧
    Encoding.decode bytes = .ok compiled.module ∧
    Encoding.Encodes compiled.module bytes ∧ Encoding.ValidBinary bytes ∧
    Interface compiled.module ∧ Behavior compiled.module ∧ Series compiled.module ∧
    Issuance compiled.module ∧
    Encoding.Represents
      (fun m => Interface m ∧ Behavior m ∧ Series m ∧ Issuance m) bytes := by
  have enc := Encoding.encode_correct _ _ atcTaxi_file
  exact ⟨atcTaxi_file, atcTaxi_file_decode, enc, Encoding.encode_valid _ _ compiled.validity
    atcTaxi_file, interface, behavior, series, issuance,
    ⟨compiled.module, enc, interface, behavior, series, issuance⟩⟩

#print axioms artifact

end Demos.ATC.Taxi
