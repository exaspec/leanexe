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
        else walk bytes fuel next (marks.setIfInBounds pos true)

def boundaries (bytes : ByteArray) : Except String (Array Bool) :=
  walk bytes bytes.size 0 (Array.replicate bytes.size false)

/-- Read a signed rel32 from the final text. The caller checks all four
bytes are present. The base for an x86 rel32 is the end of its field. -/
def relativeTarget (bytes : ByteArray) (p : Nat) : Int :=
  let byte := fun i => (bytes.data[p+i]?.getD 0).toNat
  let word := byte 0 + 256 * (byte 1 + 256 * (byte 2 + 256 * byte 3))
  (p + 4 : Nat) + (BitVec.ofNat 32 word).toInt

def marked (marks : Array Bool) (pos : Nat) : Bool :=
  marks[pos]? == some true

/-- After *all* patches, read back each displacement. This catches e.g.
overlapping fixups even if both labels name instruction starts. -/
def targetOK (s : Builder) (bytes : ByteArray) (marks : Array Bool)
    (fixup : Nat × Label) : Bool :=
  let (p, l) := fixup
  match s.labels[l]? with
  | some (some pos) =>
    decide (p + 4 ≤ bytes.size) && relativeTarget bytes p == (pos : Int) && marked marks pos
  | _ => false

def checkedLink (s : Builder) (entries : Array Nat := #[]) : Except String ByteArray := do
  let bytes ← link s
  let marks ← boundaries bytes
  if !(s.links.all (targetOK s bytes marks)) then
    throw "incorrect displacement or misaligned branch target"
  if !(entries.all (marked marks)) then throw "misaligned function entry"
  return bytes

end LeanExe.X86.Native
