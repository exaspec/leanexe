import Verified.Examples.Fold
import Verified.Examples.Arrays
import Verified.Examples.Enums
import Verified.Examples.Fields
import Library.Sorting.Insertion.Program
import Demos.BignumCalc.MessageProgram
import Library.Combinatorics.DancingLinks.Program
import Library.Arrays.MaxSegmentSum.Program
import Library.Numerics.Reductions.Word.Program
import TestSupport.OrderBook.Words
import TestSupport.Host

open TestSupport.OrderBook.Words TestSupport.Host
open Verified.Examples
open Library.Numerics.Reductions.Word

private def sample (name : String) (xs : Array UInt64) : IO String := do
  let path := s!"build/performance/inputs/{name}-{xs.size}.bin"
  IO.FS.writeBinFile path (wordBytes xs)
  return "file-u64:" ++ path

private def ascii (text : String) : Array UInt64 :=
  text.toUTF8.data.map UInt8.toUInt64

private def cover (n : Nat) : Array UInt64 := Id.run do
  let mut xs := #[251]
  for i in [:n] do
    if i > 0 then xs := xs.push 0
    for j in [:3] do xs := xs.push ((i * 11 + j) % 251 + 1).toUInt64
  return xs

def main : IO Unit := do
  let path := "build/performance/inputs/words-1m.bin"
  let xs ← readWords path
  unless xs.size == 131072 do throw (IO.userError "wrong word count")
  let raw := "file-u64:" ++ path
  line "fold" "words" "i64" [raw, u 7] (toString (Fold.words xs 7))
  line "fold" "calls" "i64" [raw] (toString (Fold.calls xs))
  let ys := xs.map fun w => w >>> (56 : UInt64)
  let small ← sample "small" ys
  line "arrays" "dot" "i64" [raw, small] (toString (Arrays.dot xs ys))
  for key in ["arrays", "libsearch"] do
    line key "count" "i64" [small, u 7] (toString (Library.Arrays.Search.count ys 7))
  let tags := ys.map (· % 4)
  let result := Enums.run (tags.map Enums.ofWord) xs
  line "enums" "run" "list:i64,i64,i64" [← sample "op" tags, raw]
    s!"{result.value} {result.steps} {result.last.ctorIdx}"
  let phases := ys.map (· % 3)
  let ps : Array Enums.Phase := phases.map fun p =>
    if p == 2 then .gas else if p == 1 then .liquid else .solid
  line "enums" "countGas" "i64" [← sample "phase" phases] (toString (Enums.countGas ps))
  line "fields" "bookTotal" "i64" [raw, small, u 0] (toString (Fields.bookTotal ⟨xs, ys, 0⟩))
  let items := xs.extract 0 4096
  line "insert" "sortInsert" "array-u64" [← sample "items" items]
    (hostArray (Library.Sorting.Insertion.sortInsert items))
  let limbs := (xs.extract 0 (xs.size - 127)).map fun x => x.toUInt32.toUInt64
  let padded := limbs ++ Array.replicate 127 0
  let digits ← sample "digits" padded
  let n := Library.Numerics.MultiPrecision.significant padded
  for key in ["multiPrecision", "bignum", "bignum3", "bignumCalc"] do
    line key "significant" "i64" [digits] (toString n)
  let msg := ascii ("mul " ++ String.ofList (List.replicate 128 '9') ++ " -123456789")
  let answer := Demos.BignumCalc.calcLine msg
  unless answer[0]? == some 48 do throw (IO.userError "invalid calculator message")
  line "bignumCalc" "calcLine" "array-u64" [← sample "message" msg] (hostArray answer)
  let dl := cover 32768
  unless Library.Combinatorics.DancingLinks.valid dl == 1 do throw (IO.userError "invalid cover")
  let nodes := Library.Combinatorics.DancingLinks.nodeCount dl
  unless nodes == 131072 do throw (IO.userError "wrong node count")
  line "dancingLinks" "nodeCount" "i64" [← sample "options" dl] (toString nodes)
  let signed := ys.map fun w => w.toInt64 - 128
  line "libmss" "mss" "i64" [← sample "signed" (signed.map Int64.toUInt64)]
    (toString (Library.Arrays.MaxSegmentSum.mss signed))
  line "folds" "productArray" "i64" [raw] (toString (productArray xs))
  line "folds" "xorArray" "i64" [raw] (toString (xorArray xs))
