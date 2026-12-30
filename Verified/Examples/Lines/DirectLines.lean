module

public import Demos.RandomChoice.Program
public import Verified.Reflect.Command

@[expose] public section

/-! Reference code for verifying the two Wasm rewrites. The compiler sees
a moved byte buffer in the line writer and no intermediate word array. -/

namespace Verified.Memory.Lines

open LeanExe Library.Numerics.Decimal.Int64Text

namespace Choice

open Demos.RandomChoice

def render (values : Array UInt64) : Bytes :=
  let total := textSize values
  let filled := values.foldl (fun s v => (putLineBytes s.1 s.2 v, s.2 + digitCount v + 1))
    (Bytes.build total fun _ => 0, (0 : UInt64))
  filled.1

verified_compile compiled :=
  [parseStep, parseArg, pick, digitCount, digitByte, textSize, putLineBytes, render,
    Demos.RandomHistogram.wordAt, putLine, putPicks]

end Choice

namespace Histogram

open Demos.RandomHistogram

@[inline] def length (counts : Array UInt64) : UInt64 :=
  LeanExe.loop 10 0 fun i pos => pos + digitCount counts[i.toNat]! + 1

def render (counts : Array UInt64) : Bytes :=
  let total := length counts
  let filled := LeanExe.loop 10 (Bytes.build total fun _ => 0, (0 : UInt64)) fun i s =>
    (Demos.RandomChoice.putLineBytes s.1 s.2 counts[i.toNat]!, s.2 + digitCount counts[i.toNat]! + 1)
  filled.1

verified_compile (exports := [parseStep, parseN, countWord, histogram, digitCount, digitByte,
    appendLine, render]) compiled :=
  [parseStep, parseN, countWord, histogram, digitCount, digitByte, Demos.RandomChoice.putLineBytes,
    render, appendLine]

end Histogram

end Verified.Memory.Lines
