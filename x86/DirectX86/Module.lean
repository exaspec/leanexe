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

def compile (m : Module) (depth : Nat := 4096) : Except String Image := do
  let count := m.imports.length + m.funcs.length
  let (_, b) ← (generate m depth).run { labels := Array.replicate count none }
  let entries ← entryOffsets b count
  return ⟨← checkedLink b entries, entries⟩

def fromWasm (bytes : ByteArray) : Except String (Module × Image) := do
  let m ← (Wasm.Encoding.decode bytes).mapError fun e => s!"Wasm decode error: {repr e}"
  return (m, ← compile m)

end LeanExe.X86.Native
