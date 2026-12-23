import DirectX86.Driver

/-! Emit a static Linux executable from one export of a LeanExe Wasm file. -/

def word (s : String) : IO UInt64 := do
  let some n := s.toNat? | throw <| IO.userError s!"expected a decimal UInt64, got {s}"
  if n ≥ 2^64 then throw <| IO.userError s!"word out of range: {s}"
  return n.toUInt64

def main (argv : List String) : IO Unit := do
  let input :: name :: output :: args := argv
    | throw <| IO.userError "usage: Emit.lean INPUT.wasm EXPORT OUTPUT.elf [WORD ...]"
  let words ← args.mapM word
  let src ← IO.FS.readBinFile input
  let bytes ← IO.ofExcept (LeanExe.X86.fromWasm src name words.toArray)
  LeanExe.X86.writeELF output bytes
