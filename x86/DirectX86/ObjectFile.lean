module

public import DirectX86.LinkProof
public import DirectX86.Object

/-! Check the ELF writer on a real artifact without reducing a large text
section to individual bytes. Recover only the text and entry offsets from
the object. Recompute all metadata and the rest of the ELF from the source
module and the recovered image. -/

@[expose] public section

namespace LeanExe.X86.Link
open LeanExe.FileNat LeanExe.X86.Native LeanExe.X86.Native.Object

def Disk.bytes (f : Disk) (off len : Nat) : List UInt8 :=
  (List.range len).map fun i => byteAt f.number (off + i)

def Disk.contents (f : Disk) : ByteArray := (f.bytes 0 f.size).toByteArray

theorem Disk.split (f : Disk) (off n m : Nat) :
    f.bytes off (n + m) = f.bytes off n ++ f.bytes (off + n) m := by
  simp [bytes, List.range_add, Function.comp_def, Nat.add_assoc]

def Disk.agrees (f : Disk) (off len : Nat) (b : ByteArray) : Bool :=
  b.size == len && natOfBytesPaired b.data.toList == f.read off len

theorem Disk.agrees_bytes {f : Disk} {off len : Nat} {b : ByteArray}
    (ok : f.agrees off len b = true) : b.data.toList = f.bytes off len := by
  simp only [agrees, Bool.and_eq_true, beq_iff_eq, natOfBytesPaired_eq] at ok
  apply List.ext_getElem
  · simp [bytes, ok.1]
  intro i hi hj
  have lt : i < len := by simpa [bytes] using hj
  simp only [bytes, List.getElem_map, List.getElem_range, ← read_byte f lt off, ← ok.2]
  exact (byteAt_natOfBytes _ _ hi).symm

/-- Read function offsets as witnesses. A bad offset table cannot skip a
check of any other descriptor field. The serializer below recomputes the
entire descriptor, including signatures, names, data and export records. -/
def Disk.entries (o : Disk) : Option (Array Nat) := do
  let start := o.offset 2
  let stop := start + o.length 2
  guard (start + 64 ≤ stop && stop ≤ o.size && o.read start 8 == 2)
  let mut p := start + 64 + 8 * o.read (start + 24) 8
  for _ in [:o.read (start + 32) 8] do
    guard (p + 16 ≤ stop)
    p := p + 16 + 8 * ((o.read (p+8) 8 + 7) / 8)
  let mut entries := #[]
  for _ in [:o.read (start + 48) 8] do
    guard (p + 24 ≤ stop)
    let entry := o.read p 8
    guard (entry < o.length 1 && entries.back?.all (· < entry))
    entries := entries.push entry
    p := p + 24 + 8 * ((o.read (p+8) 8 + o.read (p+16) 8 + 7) / 8)
  guard (p ≤ stop)
  return entries

def Disk.text (o : Disk) : ByteArray := (o.bytes 64 (o.length 1)).toByteArray

def Disk.checkLayout (o : Disk) (info : ByteArray) : Bool :=
  let n := o.length 1
  let pair := envelope n info
  o.offset 1 == 64 && 64 + n ≤ o.size &&
    o.agrees 0 64 pair.1 && o.agrees (64 + n) (o.size - (64 + n)) pair.2 &&
    o.agrees (o.offset 2) (o.length 2) info && o.offset 2 + o.length 2 ≤ o.size

theorem Disk.layout {o : Disk} {info : ByteArray} (h : o.checkLayout info = true) :
    elf o.text info = o.contents ∧ info.data.toList = o.bytes (o.offset 2) (o.length 2) ∧
    o.offset 1 = 64 ∧ 64 + o.length 1 ≤ o.size ∧ o.offset 2 + o.length 2 ≤ o.size := by
  simp only [checkLayout, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨offset, room⟩, head⟩, tail⟩, desc⟩, fits⟩ := h
  refine ⟨?_, agrees_bytes desc, offset, room, fits⟩
  have size : o.text.size = o.length 1 := by simp [text, bytes]
  apply ByteArray.ext
  apply Array.toList_inj.mp
  change ((envelope o.text.size info).1 ++ o.text ++ (envelope o.text.size info).2).data.toList =
    o.contents.data.toList
  rw [size, ByteArray.toList_data_append, ByteArray.toList_data_append,
    agrees_bytes head, agrees_bytes tail]
  simp only [contents, text, List.toList_data_toByteArray]
  have split := o.split 0 (64 + o.length 1) (o.size - (64 + o.length 1))
  rw [Nat.add_sub_of_le room, Nat.zero_add, o.split 0 64, Nat.zero_add] at split
  exact split.symm

def checkObject (m : Wasm.Module) (o : Disk) : Bool :=
  match o.entries with
  | none => false
  | some entries =>
    match describe m ⟨{}, entries⟩ with
    | .error _ => false
    | .ok info => entries.size == m.imports.length + m.funcs.length && o.checkLayout info

/-- The remaining compiler obligation is equality of the generated image
(text and function entry offsets) with the recovered image. -/
def Reconstructed (m : Wasm.Module) (o : Disk) : Prop :=
  ∃ entries info, o.entries = some entries ∧ entries.size = m.imports.length + m.funcs.length ∧
    describe m ⟨o.text, entries⟩ = .ok info ∧ elf o.text info = o.contents ∧
    info.data.toList = o.bytes (o.offset 2) (o.length 2) ∧ o.offset 1 = 64 ∧
    64 + o.length 1 ≤ o.size ∧ o.offset 2 + o.length 2 ≤ o.size

theorem reconstructed {m : Wasm.Module} {o : Disk} (ok : checkObject m o = true) :
    Reconstructed m o := by
  unfold checkObject at ok
  split at ok
  · contradiction
  next entries offsets =>
    split at ok
    · contradiction
    next info desc =>
      simp only [Bool.and_eq_true, beq_iff_eq] at ok
      exact ⟨entries, info, offsets, ok.1, desc, Disk.layout ok.2⟩

theorem Reconstructed.compileObject {m : Wasm.Module} {o : Disk} {src : ByteArray}
    (h : Reconstructed m o) (hd : Wasm.Encoding.decode src = .ok m)
    (image : ∀ entries, o.entries = some entries →
      compile m = .ok ⟨o.text, entries⟩) :
    Object.compileObject src = .ok o.contents := by
  obtain ⟨entries, info, found, _, desc, package, _⟩ := h
  have input : fromWasm src = .ok (m, ⟨o.text, entries⟩) := by
    unfold fromWasm
    rw [hd]
    change (do return (m, ← compile m)) = _
    rw [image entries found]
    rfl
  unfold Object.compileObject
  rw [input]
  change (do return elf o.text (← describe m ⟨o.text, entries⟩)) = _
  rw [desc]
  exact congrArg Except.ok package

theorem Preserved.bytes {o e : Disk} {part : Payload} (h : Preserved o e part) :
    ∃ pos, locate o e part = some pos ∧
      o.bytes (o.offset part.index) (o.length part.index) = e.bytes pos (o.length part.index) := by
  obtain ⟨pos, loc, eq⟩ := h
  refine ⟨pos, loc, List.map_congr_left fun i inside => eq i (List.mem_range.mp inside)⟩

/-- The exact text and the source-derived descriptor are both present at
their named symbols in the linked executable. -/
def Installed (m : Wasm.Module) (o e : Disk) : Prop :=
  ∃ entries info code data, o.entries = some entries ∧
    describe m ⟨o.text, entries⟩ = .ok info ∧ elf o.text info = o.contents ∧
    locate o e .code = some code ∧ locate o e .info = some data ∧
    o.text.data.toList = e.bytes code (o.length 1) ∧
    info.data.toList = e.bytes data (o.length 2)

theorem Reconstructed.install {m : Wasm.Module} {o e : Disk} (h : Reconstructed m o)
    (linked : Preserved o e .code ∧ Preserved o e .info) : Installed m o e := by
  obtain ⟨entries, info, table, _, desc, packed, records, start, _⟩ := h
  obtain ⟨code, codeAt, codeEq⟩ := linked.1.bytes
  obtain ⟨data, infoAt, infoEq⟩ := linked.2.bytes
  refine ⟨entries, info, code, data, table, desc, packed, codeAt, infoAt, ?_, records.trans infoEq⟩
  rw [Disk.text, List.toList_data_toByteArray, ← start]
  exact codeEq

#print axioms reconstructed
#print axioms Reconstructed.install
#print axioms Reconstructed.compileObject

/-- A single statement over all three disk artifacts. The last field
isolates the exact remaining obligation for full compiler equality. -/
structure Artifacts (src : ByteArray) (m : Wasm.Module) (o e : Disk) : Prop where
  decoded : Wasm.Encoding.decode src = .ok m
  layout : Reconstructed m o
  installed : Installed m o e
  compile_of_image :
    (∀ entries, o.entries = some entries → compile m = .ok ⟨o.text, entries⟩) →
    Object.compileObject src = .ok o.contents

theorem artifacts {src : ByteArray} {m : Wasm.Module} {o e : Disk}
    (hd : Wasm.Encoding.decode src = .ok m)
    (linked : Preserved o e .code ∧ Preserved o e .info) (ok : checkObject m o = true) :
    Artifacts src m o e :=
  let h := reconstructed ok
  ⟨hd, h, h.install linked, h.compileObject hd⟩

#print axioms artifacts

end LeanExe.X86.Link
