module

public import DirectX86.ScalarProfile
public import DirectX86.Control
public import DirectX86.Recognize
public import DirectX86.RegisterBytes
public import DirectX86.DecodeNative

@[expose] public section

open Wasm

namespace LeanExe.X86.Native

structure Image where
  code : ByteArray
  entries : Array Nat

variable {B : Type} [TextBuffer B]

def generate (m : Module) (depth : Nat) : Emit B Unit := do
  for i in [:m.imports.length] do
    mark i
    importStub i
  for fn in m.funcs, i in [:m.funcs.length] do
    compileFunction m (m.imports.length + i) fn depth

def entryOffsets (b : BuilderOf B) (count : Nat) : Except String (Array Nat) := do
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

/-- Account for the frame and incoming argument loads at a selected
function's entry. The linker may patch immediates but never their sizes. -/
def bodyOffset (fn : Function) : Option Nat := do
  let (_, b) ← ((do let _ ← enter { fn with locals := [] }; loadArgs fn.numParams : Build Unit).run {}).toOption
  return b.code.size

def Image.bodyOK (image : Image) (index : Nat) (fn : Function)
    (t : Runtime.Tree fn.numParams) : Bool :=
  match image.entries[index]?, bodyOffset fn with
  | some entry, some skip =>
    let next := image.entries[index+1]?.getD image.code.size
    let pos := entry + skip
    let expected := bodyBytes t
    let stop := pos + expected.length
    stop ≤ next && next ≤ image.code.size &&
      (image.code.extract pos stop).data.toList == expected
  | _, _ => false

def Image.frameOK (image : Image) (idx : Nat) (fn : Function) (extra : Nat) : Bool :=
  match image.entries[idx]? with
  | none => false
  | some start =>
    let stop := image.entries[idx+1]?.getD image.code.size
    let size := readWord image.code (start + 34)
    let charge := readWord image.code (start + 1)
    start + 59 ≤ stop && stop ≤ image.code.size &&
      checkFrame fn extra size charge
        (image.code.extract start (start + 17)).data.toList
        (image.code.extract (start + 17) (start + 38)).data.toList
        (image.code.extract (stop - 21) stop).data.toList

/-- Validate recognized stack expressions on the patched text, using
the same checks as the execution theorem. Other functions retain
the general frame and instruction checks. -/
def Image.expressionOK (image : Image) (idx : Nat) (fn : Function) : Bool :=
  match Slot.recognize fn with
  | none => true
  | some t =>
    match image.entries[idx]? with
    | none => false
    | some start =>
      let stop := image.entries[idx+1]?.getD image.code.size
      let size := readWord image.code (start + 34)
      let bytes := Slot.stackBytes fn.params.length t
      Slot.checkExpr fn size t &&
        start + 38 + bytes.length + 41 == stop &&
        (image.code.extract (start+38) (start+38+bytes.length)).data.toList == bytes

/-- Verify the entire register path between the frame transitions,
including both copies and the jump over the trap handlers. -/
def Image.registerOK (image : Image) (idx : Nat) {k : Nat} (t : Runtime.Tree k) : Bool :=
  match image.entries[idx]? with
  | none => false
  | some start =>
    let stop := image.entries[idx+1]?.getD image.code.size
    let bytes := argumentsBytes k ++ (Register.body t ++ Copy.normalBytes k)
    start + 38 + bytes.length + 41 == stop &&
      (image.code.extract (start+38) (start+38+bytes.length)).data.toList == bytes

def Image.functionOK (image : Image) (m : Module) (item : Function × Nat) : Bool :=
  let index := m.imports.length + item.2
  match selected m index item.1.numParams with
  | none => image.frameOK index item.1 0 && image.expressionOK index item.1
  | some t => image.frameOK index item.1 (peak t) && image.bodyOK index item.1 t &&
      image.registerOK index t

/-- Check the scalar source and validate import stubs, frames, and selected register bodies. -/
def checkImage (m : Module) (image : Image) : Except String Image :=
  if !scalarModule m then
    .error "direct x86 requires scalar Wasm types and instructions"
  else if !(List.range m.imports.length).all image.importOK then
    .error "incorrect import entry or stub"
  else if !m.funcs.zipIdx.all (image.functionOK m) then
    .error "incorrect frame or checked function body"
  else .ok image

def compile (m : Module) (depth : Nat := 4096) : Except String Image := do
  let count := m.imports.length + m.funcs.length
  let (_, b) ← (generate m depth).run { labels := Array.replicate count none }
  let entries ← entryOffsets b count
  checkImage m ⟨← checkedLink b entries, entries⟩

def fromWasm (bytes : ByteArray) : Except String (Module × Image) := do
  let m ← (Wasm.Encoding.decode bytes).mapError fun e => s!"Wasm decode error: {repr e}"
  return (m, ← compile m)

end LeanExe.X86.Native
