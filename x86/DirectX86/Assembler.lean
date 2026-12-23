module

public import LeanExe.Encoding.Decode
public import X86Demo.Compiler

@[expose] public section

/-! Position-independent code with fixed-width rel32 fixups. Function
indices are labels too, so a call can point in either direction. -/

namespace LeanExe.X86.Native

abbrev Label := Nat

/-- Append one chunk in the kernel. The proved compiler simplification
below retains the in-place byte-vector implementation at runtime. -/
def emitChunk (bs : List UInt8) (c : ByteArray) : ByteArray :=
  ⟨⟨c.data.toList ++ bs⟩⟩

def pushChunk (bs : List UInt8) (c : ByteArray) := bs.foldl ByteArray.push c

theorem emitChunk_eq (bs : List UInt8) (c : ByteArray) :
    emitChunk bs c = bs.foldl ByteArray.push c := by
  induction bs generalizing c with
  | nil => simp [emitChunk]
  | cons b bs ih =>
    rw [List.foldl_cons, ← ih]
    simp [emitChunk, ByteArray.data_push, List.append_assoc]

@[csimp] theorem emitChunk_runtime : emitChunk = pushChunk :=
  funext fun bs => funext fun c => emitChunk_eq bs c

#print axioms emitChunk_runtime

def put32 (code : ByteArray) (pos n : Nat) : ByteArray := Id.run do
  let mut out := code
  for i in [:4] do out := out.set! (pos+i) ((n >>> (8*i)).toUInt8)
  return out

class TextBuffer (B : Type) where
  empty : B
  size : B → Nat
  append : List UInt8 → B → B
  replace32 : B → Nat → Nat → B

@[default_instance low]
instance : TextBuffer ByteArray where
  empty := {}
  size := ByteArray.size
  append := emitChunk
  replace32 := put32

theorem TextBuffer.append_bytes (bs : List UInt8) (c : ByteArray) :
    TextBuffer.append bs c = bs.foldl ByteArray.push c := emitChunk_eq bs c

theorem TextBuffer.size_bytes (c : ByteArray) :
    TextBuffer.size c = c.size := rfl

structure BuilderOf (B : Type) [TextBuffer B] where
  code : B := TextBuffer.empty
  labels : Array (Option Nat) := #[]
  links : Array (Nat × Label) := #[]
  slots : Nat := 0

abbrev Emit (B : Type) [TextBuffer B] := StateT (BuilderOf B) (Except String)
abbrev Builder := BuilderOf ByteArray
abbrev Build := Emit ByteArray

variable {B : Type} [TextBuffer B]

def here : Emit B Nat := return TextBuffer.size (← get).code

def raw (bs : List UInt8) : Emit B Unit :=
  modify fun s => { s with code := TextBuffer.append bs s.code }

def le (width n : Nat) : List UInt8 :=
  (List.range width).map fun i => (n >>> (8*i)).toUInt8

def word (n : Nat) := le 4 n

def fresh : Emit B Label := do
  let l := (← get).labels.size
  modify fun s => { s with labels := s.labels.push none }
  return l

def mark (l : Label) : Emit B Unit := do
  let pos ← here
  unless (← get).labels[l]? == some none do throw s!"bad or duplicate label {l}"
  modify fun s => { s with labels := s.labels.set! l (some pos) }

def rel (opcode : List UInt8) (l : Label) : Emit B Unit := do
  raw opcode
  let pos ← here
  modify fun s => { s with links := s.links.push (pos, l) }
  raw [0,0,0,0]

def jump : Label → Emit B Unit := rel [0xe9]

def jcc (cc : UInt8) : Label → Emit B Unit := rel [0x0f, 0x80 + cc]

def patch (pos n : Nat) : Emit B Unit := do
  unless pos + 4 ≤ (← here) && n < 2^31 do throw "invalid frame patch"
  modify fun s => { s with code := TextBuffer.replace32 s.code pos n }

def link (s : BuilderOf B) : Except String B := do
  let mut code := s.code
  for (p, l) in s.links do
    let some (some target) := s.labels[l]? | throw s!"unbound label {l}"
    unless p+4 ≤ TextBuffer.size code && target < TextBuffer.size code do throw "fixup outside code"
    let d := (target : Int) - (p + 4 : Nat)
    unless -(2^31) ≤ d && d < 2^31 do throw "branch displacement out of range"
    code := TextBuffer.replace32 code p (d % 2^32).toNat
  return code

/-- Observe the highest slot used while emitting the body. The frame is
fixed for each invocation, even across loops and nested calls. -/
def slot (i : Nat) : Emit B (List UInt8) := do
  unless 8*(i+1) < 2^31 do throw "frame too large"
  modify fun s => { s with slots := max s.slots (i+1) }
  return word (8*i)

def loadA (i : Nat) : Emit B Unit := do raw ([0x48,0x8b,0x84,0x24] ++ (← slot i))
def loadC (i : Nat) : Emit B Unit := do raw ([0x48,0x8b,0x8c,0x24] ++ (← slot i))
def saveA (i : Nat) : Emit B Unit := do raw ([0x48,0x89,0x84,0x24] ++ (← slot i))

def moveSlot (dst src : Nat) : Emit B Unit := do
  unless dst == src do
    loadA src
    saveA dst

def constant (i : Nat) (x : UInt64) : Emit B Unit := do
  raw ([0x48,0xb8] ++ le 8 x.toNat)
  saveA i

/-- Rattle chooses the portable encoding of the integer ALU operations. -/
def binaryBytes (op : X86.Demo.BinOp) : List UInt8 :=
  (X86.Demo.assemble [op.instr .rax .rcx]).map UInt8.ofBitVec

end LeanExe.X86.Native
