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

/-- Scan a whole buffer, recording instruction starts for the linker. The
fuel bound follows from the required strict progress at every instruction. -/
def walk (bytes : ByteArray) : Nat → Nat → Array Bool → Except String (Array Bool)
  | 0, pos, marks =>
    if pos = bytes.size then .ok marks else .error "truncated code"
  | fuel+1, pos, marks =>
    if pos = bytes.size then .ok marks
    else match scanOne (decode dialect) bytes pos with
      | none => .error s!"Rattle rejected offset {pos}: {repr (bytes.extract pos (pos+15)).data}"
      | some next =>
        if next ≤ pos then .error "decoder made no progress"
        else walk bytes fuel next (marks.set! pos true)

def boundaries (bytes : ByteArray) : Except String (Array Bool) :=
  walk bytes bytes.size 0 (Array.replicate bytes.size false)

def checkTargets (s : Builder) (marks : Array Bool) : Except String Unit := do
  for (_, target) in s.links do
    let some (some pos) := s.labels[target]? | throw "missing label"
    unless marks[pos]? == some true do throw s!"misaligned target at {pos}"

def checkedLink (s : Builder) : Except String ByteArray := do
  let bytes ← link s
  let marks ← boundaries bytes
  checkTargets s marks
  return bytes

end LeanExe.X86.Native
