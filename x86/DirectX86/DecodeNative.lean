module

public import DirectX86.Assembler

@[expose] public section

/-! Check instruction boundaries in the final, patched machine code.
Rattle's strict parser rejects truncated, reserved and ambiguous forms. -/

namespace LeanExe.X86.Native

open _root_.X86 _root_.X86.Decode

def dialect := Encode.baseline .long64 [.cmov, .sse, .sse2, .sse41]

def scanOne : Parser Instr → ByteArray → Nat → Option Nat
  | .ret _, _, pos => some pos
  | .next k, bytes, pos =>
    if h : pos < bytes.size then scanOne (k bytes[pos].toBitVec) bytes (pos+1) else none
  | _, _, _ => none

def boundaries (bytes : ByteArray) : Except String (Array Bool) := do
  let mut marks := Array.replicate bytes.size false
  let mut pos := 0
  for _ in [:bytes.size] do
    if pos == bytes.size then break
    let some next := scanOne (decode dialect) bytes pos
      | throw s!"Rattle rejected offset {pos}: {repr (bytes.extract pos (pos+15)).data}"
    if next ≤ pos then throw "decoder made no progress"
    marks := marks.set! pos true
    pos := next
  unless pos == bytes.size do throw "truncated code"
  return marks

def checkedLink (s : Builder) : Except String ByteArray := do
  let bytes ← link s
  let marks ← boundaries bytes
  for (_, target) in s.links do
    let some (some pos) := s.labels[target]? | throw "missing label"
    unless marks[pos]? == some true do throw s!"misaligned target at {pos}"
  return bytes

end LeanExe.X86.Native
