module

public import DirectX86.Frame

@[expose] public section

open Wasm

namespace LeanExe.X86.Native

def globalType (g : GlobalDecl) : Except String ValueType := do
  let t ← match g.init with
    | .i32 _ => pure ValueType.i32
    | .i64 _ => pure ValueType.i64
    | .f32 _ => pure ValueType.f32
    | .f64 _ => pure ValueType.f64
    | _ => throw "non-numeric global"
  if g.declaredType.any (· != t) then throw "global type mismatch"
  return t

variable {B : Type} [TextBuffer B]

def global (index slotIndex : Nat) (write : Bool) (ty : ValueType) : Emit B Unit := do
  unless 8*index < 2^31 do throw "global index too large"
  raw [0x49,0x8b,0x4c,0x24,24]
  if write then
    loadA slotIndex
    raw ([0x48,0x89,0x81] ++ word (8*index))
  else
    raw ([0x48,0x8b,0x81] ++ word (8*index))
    narrow ty
    saveA slotIndex

/-- Calculate the exclusive end in 64 bits, so neither a large offset
nor the final width can wrap around a 32-bit Wasm address. -/
def access (f : Frame) (base : Nat) (off : UInt32) (width : UInt8) (write : Bool) :
    Emit B Unit := do
  loadA base
  raw ([0x89,0xc0, 0xb9] ++ word off.toNat ++ [0x48,0x01,0xc8, 0x48,0x8d,0x48,width])
  raw [0x49,0x8b,0x54,0x24,8, 0x48,0xc1,0xe2,16, 0x48,0x39,0xd1]
  jcc 7 f.bounds
  raw [0x49,0x03,0x04,0x24]
  if write then
    loadC (base+1)
    raw (if width == 8 then [0x48,0x89,8] else if width == 4 then [0x89,8] else [0x88,8])
  else
    raw (if width == 8 then [0x48,0x8b,0] else if width == 4 then [0x8b,0] else [0x0f,0xb6,0])
    saveA base

def pages (base : Nat) (grow : Bool) : Emit B Unit := do
  if grow then
    let failed ← fresh
    let done ← fresh
    loadA base
    raw [0x89,0xc0, 0x49,0x8b,0x4c,0x24,8, 0x48,0x01,0xc8, 0x49,0x3b,0x44,0x24,16]
    jcc 7 failed
    raw [0x49,0x89,0x44,0x24,8, 0x48,0x89,0xc8]
    jump done
    mark failed
    raw [0xb8,0xff,0xff,0xff,0xff]
    mark done
  else
    raw [0x49,0x8b,0x44,0x24,8]
  saveA base

end LeanExe.X86.Native
