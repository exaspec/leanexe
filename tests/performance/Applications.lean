import Demos.Drone.Program
import Demos.RandomHistogram.Program
import Demos.RandomHistogram.Samples
import Library.Numerics.Reductions.Word.Program
import TestSupport.OrderBook.Words
import TestSupport.Host

open TestSupport.Host TestSupport.OrderBook.Words
open Library.Numerics.Reductions.Word

private def sample (name : String) (xs : Array UInt64) : IO String := do
  let path := s!"build/performance/inputs/{name}-{xs.size}.bin"
  IO.FS.writeBinFile path (wordBytes xs)
  return "file-u64:" ++ path

private def words (row : String) : Array UInt64 :=
  (row.splitOn ",").toArray.map fun s => s.toNat!.toUInt64

def main : IO Unit := do
  let corpus ← IO.FS.lines "tests/drone/corpus.txt"
  for i in [1, 91] do
    let some row := corpus[i]? | throw (IO.userError s!"missing terrain {i}")
    let [inputs, answer] := row.splitOn "|" | throw (IO.userError s!"invalid terrain {i}")
    let xs := words inputs
    let actual := Demos.Drone.compute xs
    unless actual == words answer do throw (IO.userError s!"drone result differs for terrain {i}")
    line "drone" "compute" "array-u64" [← sample "terrain" xs] (hostArray actual)
  for xs in Demos.RandomHistogram.histogramSamples do
    if xs.size == 1000 || xs.size == 4096 then
      line "randomHistogram" "histogram" "array-u64" [← sample "histogram" xs]
        (hostArray (Demos.RandomHistogram.histogram xs))
  for file in ["words-4k", "words-1m"] do
    let path := s!"build/performance/inputs/{file}.bin"
    let xs ← readWords path
    let arg := ["file-u64:" ++ path]
    line "libwordreductions" "sumArray" "i64" arg (toString (sumArray xs))
    line "libwordreductions" "productArray" "i64" arg (toString (productArray xs))
    line "libwordreductions" "xorArray" "i64" arg (toString (xorArray xs))
