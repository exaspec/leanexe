module

import LeanExe.Encoding.Grouped
meta import LeanExe.Encoding.Grouped

open Wasm Wasm.Encoding

private def check (types : List ValueType) (expected : List UInt8) : IO Unit := do
  let out ← IO.ofExcept (Grouped.locals types)
  unless out.val == expected do
    throw (IO.userError s!"unexpected declaration for {types.length} locals")
  let .ok ((decoded, []), [0x42]) := Decoder.codeBody.run (out.val ++ [0x0b, 0x42])
    | throw (IO.userError s!"wrong expression boundary for {types.length} locals")
  unless decoded == types do throw (IO.userError "local order changed")

public def main : IO Unit := do
  check [] [0]
  check [.i64, .i64, .i64, .f32, .i64] [3, 3, 0x7e, 1, 0x7d, 1, 0x7e]
  check (List.replicate 127 .i32) [1, 127, 0x7f]
  check (List.replicate 128 .i32) [1, 0x80, 1, 0x7f]
  check (List.replicate 16384 .f64) [1, 0x80, 0x80, 1, 0x7c]
  check (List.replicate 64 [.f32, .i64]).flatten
    ([0x80, 1] ++ (List.replicate 64 [1, 0x7d, 1, 0x7e]).flatten)
  check (List.replicate 50000 .i64) [1, 0xd0, 0x86, 3, 0x7e]
  let .error (.unsupported _) := Decoder.codeBody.run [2, 0xd0, 0x86, 3, 0x7e, 1, 0x7f, 0x0b]
    | throw (IO.userError "expected the decoder's local limit at 50,001")
  let .error (.malformed _) :=
    Decoder.codeBody.run [2, 0xff, 0xff, 0xff, 0xff, 0x0f, 0x7e, 1, 0x7f, 0x0b]
    | throw (IO.userError "expected a malformed total at 2^32")
  check [.v128, .v128, .f64, .v128] [3, 2, 0x7b, 1, 0x7c, 1, 0x7b]
  let .error _ := Grouped.locals [.externref]
    | throw (IO.userError "accepted a reference local")
  IO.println "Grouped locals passed the encoding and decoder boundary tests"
