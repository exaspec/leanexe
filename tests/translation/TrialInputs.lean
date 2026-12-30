import TestSupport.TranslationTrials
import TestSupport.OrderBook.Words

open TestSupport.OrderBook.Words Translation.Trials Verified.Examples

private def sample {cost : Nat → Nat} (s : Sample cost) (file : String) :
    IO (String × Array UInt64) := do
  let path := s!"build/performance/inputs/{file}.bin"
  let xs ← readWords path
  unless xs.size == s.words.toNat do throw (IO.userError s!"unexpected word count for {file}")
  return ("file-u64:" ++ path, xs)

private def result {cost : Nat → Nat} (s : Sample cost) (key name args : String)
    (ys : Array UInt64) : IO Unit :=
  IO.println s!"{key}|{name}|array-u64|{args}|{hostArray ys}|{s.timed}|{limit cost s.words.toNat s.timed}"

def main : IO Unit := do
  let seed : Int64 := -7
  for (n, calls) in ([(131072, 128), (1048576, 16)] : List (UInt64 × Nat)) do
    let answer := (Signed.triple n seed).toUInt64
    IO.println s!"signed|triple|i64|i64:{n} i64:{seed.toUInt64}|{answer}|{calls}|4096"
  for (file, s) in [("words-4k", scanSmall), ("words-1m", scanLarge)] do
    let (arg, xs) ← sample s file
    result s "wgsl" "wordScan" s!"{arg} i64:{s.words}" (Wgsl.wordScan xs s.words)
  for s in [terrainShort, terrainLong] do
    let (arg, xs) ← sample s s!"terrain-{s.words}"
    result s "drone" "compute" arg (Demos.Drone.compute xs)
