import TestSupport.Scale
import Verified.Examples.Fold

open Wasm LeanExe.Optimization LeanExe.Pipeline Verified Verified.Memory
open Verified.Examples.Fold
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000

optimized_file base Verified.Examples.Fold.compiled.module aggressive "base.wasm"

def before : Program := body_in% "base.wasm" "calls"
def after : Program := body_in% "output.wasm" "calls"

theorem changed : Context.Same base.module before after := by
  repeat apply Translation.keep
  apply Translation.nested
  repeat first
    | apply Translation.called (a := 5) (locals := [.f64, .f32]) (tid := some 8)
    | apply Translation.keep
  all_goals rfl

def change := Translation.replace changed
def optimized.module := Context.result change
def optimized.bytes : ByteArray := binary_file% "output.wasm"

theorem optimized.file : Artifact compiled.module optimized.module optimized.bytes :=
  Translation.file base.file change (by decide +kernel) (encode_eq_of_toList (by decide +kernel))

#print axioms changed
transfer_artifact optimized Verified.Examples.Fold.compiled.module
