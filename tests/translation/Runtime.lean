import TestSupport.TranslationBatches

open Verified.Memory
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000

optimized_file libwordreductions Library.Numerics.Reductions.Word.compiled.module runtime "libwordreductions.wasm"

theorem libwordreductions.batches : Translation.Bench.Reductions libwordreductions.bytes :=
  Translation.Bench.reductions libwordreductions.file

#print axioms libwordreductions.batches

optimized_file folds Examples.SumArray.compiledFolds.module runtime "folds.wasm"

theorem folds.batches : Translation.Bench.Folds folds.bytes :=
  Translation.Bench.folds folds.file

#print axioms folds.batches

optimized_file fold Verified.Examples.Fold.compiled.module runtime "fold.wasm"

theorem fold.batches : Translation.Bench.FoldRuns fold.bytes :=
  Translation.Bench.foldRuns fold.file

#print axioms fold.batches
