import TestSupport.Translation
import TestSupport.TranslationBatches

open Wasm LeanExe.Optimization LeanExe.Pipeline Verified Verified.Memory
open Examples.SumArray
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000

optimized_file base Examples.SumArray.compiledFolds.module aggressive "base.wasm"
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

theorem optimized.file : Artifact compiledFolds.module optimized.module optimized.bytes :=
  Translation.file base.file change compiledFolds.encoded.2
    (encode_eq_of_toList (by decide +kernel))

#print axioms changed
transfer_artifact optimized Examples.SumArray.compiledFolds.module

theorem base.batches : Translation.Bench.Folds base.bytes :=
  Translation.Bench.folds base.file

theorem optimized.batches : Translation.Bench.Folds optimized.bytes :=
  Translation.Bench.folds optimized.file

#print axioms base.batches
#print axioms optimized.batches
