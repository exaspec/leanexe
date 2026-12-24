module

public import Demos.ATC.Export
public import LeanExe.Pipeline.FileBytes
public import LeanExe.Encoding.Correctness

@[expose] public section

/-! The file theorem reads `build/verified/atc.wasm` during elaboration.
`make file-atc` emits the module before checking these bytes.  The conclusion
identifies the decoded module and relates each export to the typed model. -/

namespace Demos.ATC.File

open Wasm LeanExe.Pipeline _root_.Demos.ATC _root_.Demos.ATC.Words _root_.Demos.ATC.Verified
  _root_.Demos.ATC.Export

file_theorems atc compiled "../../build/verified/atc.wasm" from compiled.bytes

theorem atc_artifact :
    let bytes := binary_file% "../../build/verified/atc.wasm"
    Wasm.Encoding.encode compiled.module = .ok bytes ∧
    Wasm.Encoding.decode bytes = .ok compiled.module ∧
    Wasm.Encoding.Encodes compiled.module bytes ∧ Wasm.Encoding.ValidBinary bytes ∧
    Interface compiled.module ∧ Wasm.Encoding.Represents Interface bytes ∧
    _root_.Verified.Ready compiled.module compiled.tables
      (_root_.Verified.initialHeap compiled.tables) compiled.module.initialStore ∧
    (∀ {p : Plan} {h : History} {s : State}, Represents p h s →
      ∀ (a : Airport) (c : Crossing) (cond : Bool) (env : HostEnv Unit) (store : Store Unit),
        Runs false env compiled.module 3 store
          ([word (decide (p.Valid a)), word s.gap, word (decide (c = p.crossing)), word cond,
            word s.approved, word s.passed, word s.readbackDue, word s.issued,
            word s.reserved].map .i64).reverse
          fun final values => final = store ∧
            (values = [.i64 1] ↔ Policy.Allows a p h (.cross c cond)) ∧
            (values = [.i64 0] ↔ ¬ Policy.Allows a p h (.cross c cond))) ∧
    ∀ (leader follower : Departure) (full timeMethod : Bool) (lead following : WakeClass)
      (startLo startHi nowLo nowHi : UInt64) (env : HostEnv Unit) (store : Store Unit),
      Runs false env compiled.module 7 store
        ([word (decide (leader.runway = follower.runway)),
          word (decide (leader.operation ≠ follower.operation)),
          word (decide (leader.aircraft ≠ follower.aircraft)), word full, word timeMethod,
          classWord lead, classWord following, startLo, startHi, nowLo, nowHi].map .i64).reverse
        fun final values => final = store ∧
          (values = [.i64 1] ↔ Wake.assess (pair leader follower full timeMethod lead following
            startLo startHi nowLo nowHi) = .intervalMet) ∧
          (values = [.i64 1] ↔
            (pair leader follower full timeMethod lead following startLo startHi nowLo
              nowHi).Valid ∧
            ∃ n, FAA.WakeInterval lead following n ∧
              Wake.Elapsed (pair leader follower full timeMethod lead following startLo startHi
                nowLo nowHi) n) ∧
          (values = [.i64 0] ↔ Wake.assess (pair leader follower full timeMethod lead following
            startLo startHi nowLo nowHi) ≠ .intervalMet) := by
  have encodes := Wasm.Encoding.encode_correct _ _ atc_file
  exact ⟨atc_file, atc_file_decode, encodes,
    Wasm.Encoding.encode_valid _ _ compiled.validity atc_file, interface,
    ⟨compiled.module, encodes, interface⟩, ready_initial,
    fun rep a c cond env store => crossing_call_policy rep a c cond env store,
    wake_call_assess⟩

#print axioms atc_artifact

end Demos.ATC.File
