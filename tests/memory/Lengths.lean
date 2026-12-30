import Verified.Memory.Pack

/-! Compile typed loop bodies with the real allocator and literal pool.
Only the test builds source expressions. Both passes receive Wasm alone. -/

open Verified Verified.Memory

def sumLiteral (bytes : Verified.Bytes.Literal) : Func [] where
  name := "loop"
  params := [.word]
  modes := [.borrowed]
  result := .word
  body := .loop (.var .here) (.word 0) (.bool true)
    (.bin .add (.var .here)
      (.letE (.bytesLiteral bytes)
        (.bytesGet .here (.bin .rem (.var (.there (.there .here))) (.word (UInt64.ofNat bytes.length))))))
  placeArgs := rfl

def inputModule (bytes : Verified.Bytes.Literal) : Wasm.Module :=
  Verified.compile (.consSig (sumLiteral bytes) .nil)

def main : IO Unit := do
  let data : Verified.Bytes.Literal := [65, 0, 255, 67, 128, 0, 123, 255]
  for bytes in [[], data ++ [1]] do
    if (packLoop (inputModule bytes) "loop").isOk then
      throw (IO.userError "accepted an empty or oversized literal")
  for length in [1:9] do
    let source := inputModule (data.take length)
    let target ← IO.ofExcept (packLoop source "loop")
    let stem := s!"build/mem-lengths/{length}"
    IO.FS.writeBinFile (stem ++ "-source.wasm") (← IO.ofExcept (Wasm.Encoding.encode source))
    IO.FS.writeBinFile (stem ++ ".wasm") (← IO.ofExcept (Wasm.Encoding.encode target))
