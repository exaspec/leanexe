module

public import DirectX86.FrameProof
public import DirectX86.ObjectFile
public import DirectX86.File

/-! Use every defined function entry in a reconstructed and linked object.
Imported functions have dispatch stubs in place of a frame. -/

@[expose] public section

namespace LeanExe.X86.Budget
open LeanExe.X86.Link LeanExe.X86.Native

/-- Extract a short interval once before reading its individual bytes. -/
def part (e : Disk) (off len : Nat) : List UInt8 :=
  (fileBytes (e.read off len) len).map UInt8.ofBitVec

theorem part_eq (e : Disk) (off len : Nat) : part e off len = e.bytes off len := by
  simp only [part, fileBytes, List.map_map, Disk.bytes]
  apply List.map_congr_left
  intro i mem
  simp only [Function.comp_apply, read_byte e (List.mem_range.mp mem)]

def checkEntry (m : Wasm.Module) (o e : Disk) (entries : Array Nat) (code : Nat)
    (item : Wasm.Function × Nat) : Bool :=
  let idx := m.imports.length + item.2
  match entries[idx]? with
  | none => false
  | some off =>
    let stop := entries[idx+1]?.getD (o.length 1)
    let start := code + off
    off + 59 ≤ stop && stop ≤ o.length 1 &&
      checkFrame item.1 (extraWords m idx item.1) (e.read (start+34) 4) (e.read (start+1) 4)
        (part e start 17) (part e (start+17) 21) (part e (code + (stop-21)) 21)

def checkAll (m : Wasm.Module) (o e : Disk) : Bool :=
  match o.entries, locate o e .code with
  | some entries, some code => m.funcs.zipIdx.all (checkEntry m o e entries code)
  | _, _ => false

def Guarded (m : Wasm.Module) (o e : Disk) : Prop :=
  ∃ entries code, o.entries = some entries ∧ locate o e .code = some code ∧
    entries.size = m.imports.length + m.funcs.length ∧
    ∀ i fn, m.funcs[i]? = some fn →
      let idx := m.imports.length + i
      ∃ off, entries[idx]? = some off ∧
        let stop := entries[idx+1]?.getD (o.length 1)
        let start := code + off
        off + 59 ≤ stop ∧ stop ≤ o.length 1 ∧
          FrameContract fn (extraWords m idx fn) (e.read (start+34) 4) (e.read (start+1) 4)
            (e.bytes start 17) (e.bytes (start+17) 21) (e.bytes (code + (stop-21)) 21)

theorem guarded {src : ByteArray} {m : Wasm.Module} {o e : Disk} (files : Artifacts src m o e)
    (ok : checkAll m o e = true) : Guarded m o e := by
  obtain ⟨entries, _, table, length, _⟩ := files.layout
  obtain ⟨_, _, code, _, _, _, _, atCode, _⟩ := files.installed
  simp only [checkAll, table, atCode, List.all_eq_true] at ok
  refine ⟨entries, code, table, atCode, length, fun i fn atFn => ?_⟩
  have hit := ok (fn, i) (List.mk_mem_zipIdx_iff_getElem?.mpr atFn)
  dsimp only [checkEntry] at hit
  split at hit
  next => contradiction
  next off found =>
    simp only [Bool.and_eq_true, decide_eq_true_eq, part_eq] at hit
    exact ⟨off, found, hit.1.1, hit.1.2, frameContract hit.2⟩

#print axioms guarded

end LeanExe.X86.Budget
