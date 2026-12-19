module

public import DirectX86.Control
public import DirectX86.DecodeNative

@[expose] public section

open Wasm

namespace LeanExe.X86.Native

structure Image where
  code : ByteArray
  entries : Array Nat

def generate (m : Module) (depth : Nat) : Build Unit := do
  for i in [:m.imports.length] do
    mark i
    importStub i
  for fn in m.funcs, i in [:m.funcs.length] do
    compileFunction m (m.imports.length + i) fn depth

def entryOffsets (b : Builder) (count : Nat) : Except String (Array Nat) := do
  let mut entries := #[]
  for i in [:count] do
    let some (some pos) := b.labels[i]? | throw s!"missing entry {i}"
    entries := entries.push pos
  return entries

/-- Validate the only instruction with a variable immediate against
Rattle's portable encoder. The remaining bytes are fixed and proved once. -/
def dispatchOK (idx : Nat) (code : List _root_.X86.Byte) : Bool :=
  open _root_.X86 in
  let setIndex := Instr.move (.mov .b32 (.reg (.low .rdx) (.imm (Bits.ofNat 32 idx))))
  idx < 2^32 && code.length == 22 &&
    encodePortably (Encode.baseline .long64 []) setIndex == some (code.take 5) &&
    code.drop 5 == callbackBytes.map UInt8.toBitVec

def Image.importOK (image : Image) (idx : Nat) : Bool :=
  let off := 22 * idx
  image.entries[idx]? == some off &&
    dispatchOK idx ((image.code.extract off (off + 22)).data.toList.map UInt8.toBitVec)

/-- Check entry locations and the final, patched bytes before returning
the module image. -/
def checkImports (count : Nat) (image : Image) : Except String Image :=
  if (List.range count).all image.importOK then .ok image
  else .error "incorrect import entry or stub"

def compile (m : Module) (depth : Nat := 4096) : Except String Image := do
  let count := m.imports.length + m.funcs.length
  let (_, b) ← (generate m depth).run { labels := Array.replicate count none }
  let entries ← entryOffsets b count
  checkImports m.imports.length ⟨← checkedLink b entries, entries⟩

def fromWasm (bytes : ByteArray) : Except String (Module × Image) := do
  let m ← (Wasm.Encoding.decode bytes).mapError fun e => s!"Wasm decode error: {repr e}"
  return (m, ← compile m)

end LeanExe.X86.Native
