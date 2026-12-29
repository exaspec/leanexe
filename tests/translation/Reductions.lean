import TestSupport.Translation
import TestSupport.TranslationBatches
import TestSupport.WordSession

open Wasm LeanExe.Optimization LeanExe.Pipeline Verified Verified.Memory
open Library.Numerics.Reductions.Word
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000

optimized_file base Library.Numerics.Reductions.Word.compiled.module aggressive "base.wasm"
run_cmd Verified.Wasi.Reflect.emitValidity `base ``base.module
#print axioms base.validity

def before : Program := body_in% "base.wasm" "xorArray"
def after : Program := body_in% "output.wasm" "xorArray"

theorem changed : Context.Same base.module before after :=
  Translation.loops (bytes := (Encoding.programInto after []).getD [])
    (by decide +kernel) (by decide +kernel)

def change := Translation.replace changed
def optimized.module := Context.result change
def optimized.bytes : ByteArray := binary_file% "output.wasm"

theorem optimized.file : Artifact compiled.module optimized.module optimized.bytes :=
  Translation.file base.file change compiled.encoded.2
    (encode_eq_of_toList (by decide +kernel))

#print axioms changed
transfer_artifact optimized Library.Numerics.Reductions.Word.compiled.module

theorem base.batches : Translation.Bench.Reductions base.bytes :=
  Translation.Bench.reductions base.file

theorem optimized.batches : Translation.Bench.Reductions optimized.bytes :=
  Translation.Bench.reductions optimized.file

#print axioms base.batches
#print axioms optimized.batches

namespace Supplement

theorem sumArray_master : ∃ m, Wasm.Encoding.decode optimized.bytes = .ok m ∧
    Verified.Master m compiled.tables "sumArray" compiled.sumArray.bound
      (fun _ => True) (fun (xs : Array UInt64) y => y = xs.toList.sum) :=
  optimized.file.master Library.Numerics.Reductions.Word.sumArray_master

#print axioms sumArray_master

theorem productArray_master : ∃ m, Wasm.Encoding.decode optimized.bytes = .ok m ∧
    Verified.Master m compiled.tables "productArray" compiled.productArray.bound
      (fun _ => True) (fun (xs : Array UInt64) y => y = xs.toList.prod) :=
  optimized.file.master Library.Numerics.Reductions.Word.productArray_master

#print axioms productArray_master

theorem xorArray_master : ∃ m, Wasm.Encoding.decode optimized.bytes = .ok m ∧
    Verified.Master m compiled.tables "xorArray" compiled.xorArray.bound
      (fun _ => True) (fun (xs : Array UInt64) y => y = xs.toList.foldl (· ^^^ ·) 0) :=
  optimized.file.master Library.Numerics.Reductions.Word.xorArray_master

#print axioms xorArray_master

open Reuse Verified.Examples.HostArrays LeanExe.Runtime

theorem session : ∃ m, Wasm.Encoding.decode optimized.bytes = .ok m ∧
    ∀ (env : HostEnv Unit) (xs : Array UInt64), xs.size ≤ 536862201 →
      Runs false env m 0 m.initialStore [.i64 (arrayBytes xs.size)] fun final out =>
        ∃ p : UInt64, out = [.i64 p] ∧ p.toNat = 4144 ∧
          ∀ n, Cycles m env p xs n (writeArray final p xs) :=
  sessionFor optimized.file

#print axioms session

end Supplement
