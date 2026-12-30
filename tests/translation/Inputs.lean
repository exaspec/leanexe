import TestSupport.TranslationBatches
import TestSupport.OrderBook.Words

open TestSupport.OrderBook.Words Translation.Bench
open Library.Numerics.Reductions.Word Verified.Examples

private def line (s : Sample) (key name args : String) (value : UInt64) : IO Unit :=
  IO.println s!"{key}|{name}|i64|{args}|{value}|{s.timed}|{heapLimit s.words s.timed}"

def main : IO Unit := do
  for (file, s) in [("words-4k", short), ("words-1m", long)] do
    let path := s!"build/performance/inputs/{file}.bin"
    let xs ← readWords path
    unless xs.size == s.words do throw (IO.userError s!"unexpected word count for {file}")
    let arg := "file-u64:" ++ path
    line s "libwordreductions" "sumArray" arg (sumArray xs)
    line s "libwordreductions" "productArray" arg (productArray xs)
    line s "libwordreductions" "xorArray" arg (xorArray xs)
    if xs.size == extra.words then
      line extra "folds" "productArray" arg (Examples.SumArray.productArray xs)
      line extra "folds" "xorArray" arg (Examples.SumArray.xorArray xs)
      line extra "fold" "words" (arg ++ " i64:7") (Fold.words xs 7)
      line extra "fold" "calls" arg (Fold.calls xs)
