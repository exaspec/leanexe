module

public import Demos.RandomChoice.Program
public import Verified.Reflect.Command

@[expose] public section

/-! Reference code for verifying the two Wasm rewrites. The compiler sees
a moved byte buffer in the line writer and no intermediate word array. -/

namespace Verified.Memory.Lines

open LeanExe Library.Numerics.Decimal.Int64Text

def writeLine (text : Bytes) (pos v : UInt64) : Bytes :=
  let len := digitCount v
  (LeanExe.loop len text fun k t => t.set (pos + k) (digitByte v (len - 1 - k))).set (pos + len) 10

namespace Choice

open Demos.RandomChoice

def render (values : Array UInt64) : Bytes :=
  let total := textSize values
  let filled := values.foldl (fun s v => (writeLine s.1 s.2 v, s.2 + digitCount v + 1))
    (Bytes.build total fun _ => 0, (0 : UInt64))
  filled.1

verified_compile (exports := [parseStep, parseArg, pick, digitCount, digitByte, textSize, putLine,
    render, Demos.RandomHistogram.wordAt, putLineBytes, putPicks]) compiled :=
  [parseStep, parseArg, pick, digitCount, digitByte, textSize, writeLine, render,
    Demos.RandomHistogram.wordAt, putLineBytes, putPicks, putLine]

end Choice

namespace Histogram

open Demos.RandomHistogram

@[inline] def length (counts : Array UInt64) : UInt64 :=
  LeanExe.loop 10 0 fun i pos => pos + digitCount counts[i.toNat]! + 1

def render (counts : Array UInt64) : Bytes :=
  let total := length counts
  let filled := LeanExe.loop 10 (Bytes.build total fun _ => 0, (0 : UInt64)) fun i s =>
    (writeLine s.1 s.2 counts[i.toNat]!, s.2 + digitCount counts[i.toNat]! + 1)
  filled.1

verified_compile (exports := [parseStep, parseN, countWord, histogram, digitCount, digitByte,
    appendLine, render]) compiled :=
  [parseStep, parseN, countWord, histogram, digitCount, digitByte, writeLine, render, appendLine]

end Histogram

end Verified.Memory.Lines
