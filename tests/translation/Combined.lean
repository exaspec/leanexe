import TestSupport.Scale
import TestSupport.TranslationBatches

open Wasm LeanExe.Optimization LeanExe.Pipeline Verified Verified.Memory
open Verified.Examples.Fold
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000

optimized_file base Verified.Examples.Fold.compiled.module aggressive "base.wasm"
run_cmd Verified.Wasi.Reflect.emitValidity `base ``base.module
#print axioms base.validity

def before : Program := body_in% "base.wasm" "calls"
def after : Program := body_in% "output.wasm" "calls"

theorem changed : Context.Same base.module before after := by
  repeat apply Translation.keep
  apply Translation.nested
  repeat first
    | apply Translation.called (a := 5) (locals := [.f64, .f32]) (tid := some 8)
    | apply Translation.keep
  all_goals rfl

def words : Program := body_in% "base.wasm" "words"
def result : Program := body_in% "output.wasm" "words"

def bounded := (Context.chain (IntegerLoops.edit base.module) (foldIntervals base.module)) words

theorem wordScale : Context.Same base.module bounded.val result := by
  repeat apply Translation.keep
  apply Translation.nested
  repeat first
    | apply Translation.scaled (block := false)
    | apply Translation.keep
    | rfl

theorem wordChange : Context.Same base.module words result :=
  fun fuel _ st s env => (bounded.property fuel st s env).trans (wordScale fuel st s env)

def change := Context.chain (Translation.replace changed) (Translation.replace wordChange)
def optimized.module := Context.result change
def optimized.bytes : ByteArray := binary_file% "output.wasm"

theorem optimized.file : Artifact compiled.module optimized.module optimized.bytes :=
  Translation.file base.file change compiled.encoded.2
    (encode_eq_of_toList (by decide +kernel))

#print axioms changed
#print axioms wordChange
transfer_artifact optimized Verified.Examples.Fold.compiled.module

theorem base.batches : Translation.Bench.FoldRuns base.bytes :=
  Translation.Bench.foldRuns base.file

theorem optimized.batches : Translation.Bench.FoldRuns optimized.bytes :=
  Translation.Bench.foldRuns optimized.file

#print axioms base.batches
#print axioms optimized.batches
