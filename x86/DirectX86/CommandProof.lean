module

public import DirectX86.Object
public import DirectX86.Dispatch
public import DirectX86.LinkProof
public import DirectX86.File
public import Verified.Wasi.ABI

@[expose] public section

/-! Identify the Preview 1 interface in the executable. Read the runtime
descriptor through its load segment and use its offsets into lx_code. -/

namespace LeanExe.X86.Command
open LeanExe.X86.Link LeanExe.X86.Native LeanExe.X86.Native.Object

def matchesBytes (f : Disk) (off stop : Nat) (bytes : ByteArray) : Bool :=
  off + bytes.size ≤ stop &&
  f.read off bytes.size == FileNat.natOfBytesPaired bytes.data.toList

def importNames : ByteArray :=
  Verified.Wasi.ABI.imports.foldl (fun out im =>
    blob (blob out im.module.toUTF8) im.name.toUTF8) {}

/-- The three import records. All transfer arguments and the errno are
i32. Exit takes one i32 argument and has no results. -/
def importRecords : ByteArray :=
  let transfer := fun off => pad ((longs [off,4,1] ++ List.replicate 5 0x7f).toByteArray)
  transfer 0 ++ transfer 22 ++ pad ((longs [44,1,0] ++ [0x7f]).toByteArray)

/-- Return file offsets for the import stubs and the nullary entry
function. Check the typed function table, all import names and the first
export, including the export kind. Skip the variable-sized data records. -/
def interfaceAt (o e : Disk) (start : Nat) : Option (Nat × Nat) := do
  let code ← locate o e .code
  let info ← locate o e .info
  let stop := info + o.length 2
  guard (info + 64 ≤ stop && e.read info 8 == 2 && e.read (info+40) 8 == 3)
  let count := e.read (info+48) 8
  guard (3 ≤ start && start < count && 0 < e.read (info+56) 8)
  let mut p := info + 64 + 8 * e.read (info+24) 8
  for _ in [:e.read (info+32) 8] do
    guard (p+16 ≤ stop)
    p := p + 16 + 8 * ((e.read (p+8) 8 + 7) / 8)
  guard (matchesBytes e p stop importRecords && e.read (p+96) 8 == 66)
  let mut entry := 0
  let mut prev := 0
  for i in [:count] do
    guard (p+24 ≤ stop)
    let offset := e.read p 8
    guard (offset < o.length 1 && (i == 0 || prev < offset))
    prev := offset
    let types := e.read (p+8) 8 + e.read (p+16) 8
    if i == start then
      guard (types == 0)
      entry := offset
    p := p + 24 + 8 * ((types+7)/8)
  guard (matchesBytes e p stop importNames)
  let first := blob (longs [start,0,0,0]).toByteArray "_start".toUTF8
  guard (matchesBytes e (p + importNames.size) stop first)
  return (code, code + entry)

def stubs : Option (List _root_.X86.Byte) := do
  let (_, b) ← ((do importStub 0; importStub 1; importStub 2 : Build Unit).run {}).toOption
  return b.code.data.toList.map UInt8.toBitVec

def checkStubs (o e : Disk) (start : Nat) : Bool :=
  match interfaceAt o e start with
  | some (code, _) => fileOk stubs (e.read code 66) 66
  | none => false

/-- The source import order and exported index agree with the descriptor.
The linked code at offsets 0, 22 and 44 is exactly the three emitted stubs.
This says nothing about the behavior of the C callback. -/
def Wired (m : Wasm.Module) (o e : Disk) (start : Nat) : Prop :=
  m.imports = Verified.Wasi.ABI.imports ∧ m.findExport "_start" = some start ∧
    ∃ code entry, interfaceAt o e start = some (code, entry) ∧
      stubs = some (fileBytes (e.read code 66) 66)

theorem wired {m : Wasm.Module} {o e : Disk} {start : Nat}
    (imports : m.imports = Verified.Wasi.ABI.imports)
    (exported : m.findExport "_start" = some start)
    (h : checkStubs o e start = true) : Wired m o e start := by
  unfold checkStubs at h
  split at h
  next code entry found => exact ⟨imports, exported, code, entry, found, of_fileOk h⟩
  next => contradiction

#print axioms wired

/-- The compiler emits the instruction bytes proved in Dispatch for each
of the three Preview 1 imports. -/
theorem slice (idx : Fin 3) :
    stubs.map (fun block => dispatchOK idx.val ((block.drop (22 * idx.val)).take 22)) =
      some true := by
  revert idx
  decide +kernel

/-- Resolve the linked code through the descriptor, then execute the exact
22-byte slice for any of the three imports. -/
def Dispatches (o e : Disk) (start : Nat) : Prop :=
  ∃ code entry, interfaceAt o e start = some (code, entry) ∧
    ∀ idx : Fin 3, Dispatch.Handles idx.val
      (((fileBytes (e.read code 66) 66).drop (22 * idx.val)).take 22)

theorem Wired.dispatch {m : Wasm.Module} {o e : Disk} {start : Nat}
    (h : Wired m o e start) : Dispatches o e start := by
  obtain ⟨_, _, code, entry, here, eq⟩ := h
  refine ⟨code, entry, here, fun idx => ?_⟩
  have found := slice idx
  rw [eq, Option.map_some, Option.some.injEq] at found
  exact Dispatch.handles found

#print axioms Wired.dispatch

end LeanExe.X86.Command
