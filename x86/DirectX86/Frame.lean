module

public import DirectX86.Assembler

@[expose] public section

/-! Each function follows the same System V interface as an exported
entry. RDI points to the instance, RSI to a vector that holds parameters
on entry and results on success. EAX is zero or a trap code. -/

open Wasm

namespace LeanExe.X86.Native

structure Frame where
  budgetPos : Nat
  reservePos : Nat
  returned : Label
  exit : Label
  bounds : Label
  division : Label
  locals : List ValueType
  results : List ValueType

/-- Fixed displacements keep each short argument transfer independently
checkable. The vector and stack frame do not overlap. -/
def argumentBytes (i : Nat) : List UInt8 :=
  [0x48,0x8b,0x86] ++ word (8*i) ++ [0x48,0x89,0x84,0x24] ++ word (8*i)

def argumentsBytes : Nat → List UInt8
  | 0 => []
  | n+1 => argumentsBytes n ++ argumentBytes n

def resultBytes (i : Nat) : List UInt8 :=
  [0x48,0x8b,0x84,0x24] ++ word (8*i) ++ [0x49,0x89,0x45,0]

/-- Fixed displacements put each word local directly after the incoming
arguments. Cap unrolling so a large declared count keeps the compact copy. -/
def directFrame (f : Function) : Bool :=
  (f.locals.isEmpty && f.params.length ≤ 8) ||
    (f.params.length + f.locals.length ≤ 64 && f.results.length == 1)

def nextWord (back : UInt8) : List UInt8 :=
  [0x48,0x89,0x07, 0x48,0x83,0xc7,8, 0xff,0xc9, 0x75,back]

def copyWords : List UInt8 :=
  [0x48,0x8b,0x06, 0x48,0x83,0xc6,8] ++ nextWord 0xee

def zeroWords := nextWord 0xf5

variable {B : Type} [TextBuffer B]

def enter (f : Function) : Emit B Frame := do
  let locals := f.params ++ f.locals
  if (locals.length + f.results.length + 4) * 8 ≥ 2^31 then throw "frame too large"
  modify fun s => { s with slots := locals.length }
  -- Charge the return address, two saved registers and the aligned frame.
  raw [0xb8]
  let budgetPos ← here
  raw (word 0 ++ [0x48,0x39,0x47,32, 0x73,6, 0xb8,4,0,0,0, 0xc3, 0x48,0x29,0x47,32])
  raw [0x41,0x54, 0x41,0x55, 0x49,0x89,0xfc, 0x49,0x89,0xf5, 0x48,0x81,0xec]
  let reservePos ← here
  raw (word 0)
  if directFrame f then
    raw (argumentsBytes f.params.length)
    for i in [:f.locals.length] do
      constant (f.params.length+i) 0
  else
    raw [0x48,0x89,0xe7]  -- RDI = RSP
    if !f.params.isEmpty then
      raw ([0xb9] ++ word f.params.length ++ copyWords)
    if !f.locals.isEmpty then
      raw ([0x31,0xc0,0xb9] ++ word f.locals.length ++ zeroWords)
  return ⟨budgetPos, reservePos, ← fresh, ← fresh, ← fresh, ← fresh, locals, f.results⟩

def fault (f : Frame) (code : UInt8) : Emit B Unit := do
  raw [0xb8,code,0,0,0]
  jump f.exit

def leave (f : Frame) (extraWords : Nat := 0) : Emit B Unit := do
  mark f.returned
  if !f.results.isEmpty then
    let _ ← slot (f.locals.length + f.results.length - 1)
    if f.results.length == 1 then
      raw (resultBytes f.locals.length)
    else
      raw ([0x4c,0x89,0xef, 0x48,0x8d,0xb4,0x24] ++ word (8*f.locals.length) ++
        [0xb9] ++ word f.results.length ++ copyWords)
  raw [0x31,0xc0]
  jump f.exit
  mark f.bounds
  fault f 2
  mark f.division
  fault f 3
  mark f.exit
  -- RSP is 8 modulo 16 on entry and 0 modulo 16 at every CALL.
  let size := (← get).slots / 2 * 16 + 8
  patch f.reservePos size
  let charge := size + 24 + 8 * extraWords
  patch f.budgetPos charge
  raw ([0x49,0x81,0x44,0x24,32] ++ word charge ++ [0x48,0x81,0xc4] ++ word size ++
    [0x41,0x5d, 0x41,0x5c, 0xc3])

def narrow (t : ValueType) : Emit B Unit := do
  if t == .i32 || t == .f32 then raw [0x89,0xc0]

def invoke (f : Frame) (index start count : Nat) : Emit B Unit := do
  let _ ← slot (start + count - 1)
  raw ([0x4c,0x89,0xe7, 0x48,0x8d,0xb4,0x24] ++ (← slot start))
  rel [0xe8] index
  raw [0x85,0xc0]
  jcc 5 f.exit

def callbackBytes : List UInt8 :=
  [0x48,0x8b,0x47,40,0x48,0x85,0xc0,0x74,2,0xff,0xe0,0xb8,5,0,0,0,0xc3]

/-- Pass the import index as a third argument to the host callback.
Missing callbacks trap without performing an indirect call. -/
def importStub (index : Nat) : Emit B Unit := do
  raw ([0xba] ++ word index ++ callbackBytes)

end LeanExe.X86.Native
