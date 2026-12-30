import Library.Random.Lcg.Program
import Library.Random.Xorshift.Program
import Library.Sorting.Insertion.Program
import Demos.Gpt32.Program
import TestSupport.OrderBook.Words
import TestSupport.Host

open TestSupport.Host TestSupport.OrderBook.Words

private def inputs := "build/performance/inputs"

private def sample (name : String) (n : Nat) : IO (String × Array UInt64) := do
  let bytes ← IO.FS.readBinFile s!"{inputs}/{name}.bin"
  unless 8 * n ≤ bytes.size do throw (IO.userError s!"short input {name}")
  let path := s!"{inputs}/{name}-{n}.bin"
  IO.FS.writeBinFile path (bytes.extract 0 (8 * n))
  return (s!"file-u64:{path}", ← readWords path)

private def floats (name : String) (n : Nat) : IO (String × Array Float32) := do
  let (arg, words) ← sample name n
  return (arg, words.map fun w => Float32.ofBits w.toUInt32)

private def result (xs : Array Float32) := hostArray (xs.map fun x => x.toBits.toUInt64)

def main : IO Unit := do
  for n in [131072, 1048576] do
    let args := [u n, u 7]
    line "lcg" "advance" "i64" args (toString (Library.Random.Lcg.advance n 7))
    line "xorshift" "advance" "i64" args (toString (Library.Random.Xorshift.advance n 7))
  for n in [1024, 4096] do
    let (arg, xs) ← sample "words-4k" n
    line "libsort" "sortInsert" "array-u64" [arg] (hostArray (Library.Sorting.Insertion.sortInsert xs))
  for n in [128, 768] do
    let (xarg, x) ← floats "x-768" n
    let (barg, b) ← floats "b-768" n
    let (garg, g) ← floats "g-768" n
    let (warg, w) ← floats "w-768x768" (n * n)
    let d := n.toUInt64
    let nf := d.toFloat32
    line "gpt32" "linear32" "array-u64" [xarg, warg, barg, u d, u d]
      (result (Demos.Gpt32.linear32 x w b d d))
    line "gpt32" "layerNorm32" "array-u64" [xarg, garg, barg, u d, s!"f32:{nf.toBits}"]
      (result (Demos.Gpt32.layerNorm32 x g b d nf))
