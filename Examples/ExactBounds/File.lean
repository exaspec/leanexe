module

public import Examples.ExactBounds.Compiled
public import LeanExe.Pipeline.FileBytes

@[expose] public section

/-! Checked after `make emit-exactBounds` writes `build/verified/exactBounds.wasm`: the file holds
`encode compiled.module`, decodes to that module, encodes it under the binary format's grammar,
and is a valid binary, and the module has the interface of `interface` and exports `reluBounds`
and `lipschitzRange` that meet `reluBounds_correct` and `lipschitzRange_correct`. -/

namespace Examples.ExactBounds.File

open Wasm LeanExe.Pipeline Examples.ExactBounds

file_theorems exactBounds compiled "../../build/verified/exactBounds.wasm" from compiled.bytes

/-- `Wasm.Encoding.decode` reads the bytes of `build/verified/exactBounds.wasm` as
`compiled.module`, and the bytes are its encoding under `Wasm.Encoding.Encodes`, the repository's
grammar for the binary format.  `compiled.module` is valid, so the bytes are a valid binary
(`Wasm.Encoding.ValidBinary`); validity's shape gives the module no imports of other kinds, start
function, element segment, or tag.  The module has no function imports and no data segment, its
exports are those that the theorem lists, function 2, `reluBounds`, takes six `i64` values and
returns one `i64` value, and function 3, `lipschitzRange`, takes four `i64` values and returns
three `i64` values.  From any store, in any host environment, on any words passed in parameter
order, every run of function 2 or 3 with enough fuel returns without a trap, leaves the store
unchanged, and returns the results that `ReluOutcome` or `RangeOutcome` states. -/
theorem exactBounds_wasm :
    Wasm.Encoding.decode (binary_file% "../../build/verified/exactBounds.wasm") =
        .ok compiled.module ∧
      Wasm.Encoding.Encodes compiled.module (binary_file% "../../build/verified/exactBounds.wasm") ∧
      Wasm.Encoding.ValidBinary (binary_file% "../../build/verified/exactBounds.wasm") ∧
      Wasm.Encoding.Spec.Validity.Module compiled.module ∧
      compiled.module.imports = [] ∧ Wasm.Encoding.Spec.dataSegments compiled.module = [] ∧
      Wasm.Encoding.Spec.exports compiled.module =
        [(0, "alloc", 0), (0, "release", 1), (0, "reluBounds", 2), (0, "lipschitzRange", 3),
          (3, "allocCount", 2), (3, "freeCount", 3), (2, "memory", 0)] ∧
      (compiled.module.funcs[2]?.map fun f => (f.params, f.results)) =
        some (List.replicate 6 .i64, [.i64]) ∧
      (compiled.module.funcs[3]?.map fun f => (f.params, f.results)) =
        some (List.replicate 4 .i64, List.replicate 3 .i64) ∧
      (∀ (env : HostEnv Unit) (store : Store Unit) (l u a b c d : UInt64),
        Runs false env compiled.module 2 store
          [.i64 l, .i64 u, .i64 a, .i64 b, .i64 c, .i64 d].reverse
          (ReluOutcome store l u a b c d)) ∧
      (∀ (env : HostEnv Unit) (store : Store Unit) (a b h m : UInt64),
        Runs false env compiled.module 3 store [.i64 a, .i64 b, .i64 h, .i64 m].reverse
          (RangeOutcome store a b h m)) :=
  ⟨exactBounds_file_decode, Wasm.Encoding.encode_correct compiled.module _ exactBounds_file,
    Wasm.Encoding.encode_valid compiled.module _ compiled.validity exactBounds_file,
    compiled.validity, interface.1, interface.2.1, interface.2.2.1, interface.2.2.2.1,
    interface.2.2.2.2, reluBounds_correct, lipschitzRange_correct⟩

#print axioms exactBounds_wasm

end Examples.ExactBounds.File
