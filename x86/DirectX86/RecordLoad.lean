module

public import DirectX86.LoadRun
public import DirectX86.LoadCode
public import DirectX86.RecordAddress

/-! Locate and certify the load and its trap handler within the same
linked function as the record expression. -/

@[expose] public section

namespace LeanExe.X86.Slot
open LeanExe.X86.Link LeanExe.X86.Bounds

def childDelta : Nat := 0x16eb

theorem child_load :
    Bounds.Runs (loadBytes 13 0 childDelta) failure 13 0 childDelta :=
  Bounds.run (by decide +kernel)

theorem child_patch :
    Native.put32 (loadBytes 13 0 0).toByteArray 36 childDelta =
      (loadBytes 13 0 childDelta).toByteArray := by
  unfold Native.put32
  simp only [Std.Legacy.Range.forIn_eq_forIn_range']
  decide +kernel

def loadOK (o e : Disk) (start : Nat) : Bool :=
  match o.entries, locate o e .code with
  | some entries, some pos =>
    match entries[4]?, entries[5]? with
    | some lo, some hi =>
      let dest := start+163+childDelta
      lo ≤ start && start+178 ≤ dest && dest+20 < hi &&
        e.agrees (pos+start+123) 55 (loadBytes 13 0 childDelta).toByteArray &&
        e.agrees (pos+dest) 10 failure.toByteArray
    | _, _ => false
  | _, _ => false

def ChildLoad (src : ByteArray) (m : Wasm.Module) (o e : Disk) (start next : Nat) : Prop :=
  Artifacts src m o e ∧ Address32 m o e start ∧ LocalUpdates m o e (start+178) next ∧
    ∃ entries pos lo hi, o.entries = some entries ∧ locate o e .code = some pos ∧
      entries[4]? = some lo ∧ entries[5]? = some hi ∧
      let dest := start+163+childDelta
      let bytes := e.bytes (pos+start+123) 55
      lo ≤ start ∧ start+178 ≤ dest ∧ dest+20 < hi ∧
      (∀ (f : Native.Frame) (b : Native.Builder), f.locals.length = 13 →
        (Native.plain m f 0 [.i32] (.load64 0)).run b =
          .ok ([.i64], reserveLoad b f 13 0)) ∧
      Native.put32 (loadBytes 13 0 0).toByteArray 36 childDelta = bytes.toByteArray ∧
      Bounds.Runs bytes (e.bytes (pos+dest) 10) 13 0 childDelta

theorem ChildSegment.load {src : ByteArray} {m : Wasm.Module} {o e : Disk} {start next : Nat}
    (h : ChildSegment src m o e start) (mem : m.memory.isNone = false)
    (address : Address32 m o e start) (rest : LocalUpdates m o e (start+178) next)
    (ok : loadOK o e start = true) : ChildLoad src m o e start next := by
  have files := h.1.1.1
  obtain ⟨_, pos, loc, _⟩ := h
  obtain ⟨entries, _, found, _⟩ := files.layout
  simp only [loadOK, found, loc] at ok
  split at ok
  next lo hi low high =>
    simp only [Bool.and_eq_true, decide_eq_true_eq] at ok
    obtain ⟨⟨⟨⟨before, apart⟩, after⟩, bytes⟩, handler⟩ := ok
    have one := Disk.agrees_bytes bytes
    have two := Disk.agrees_bytes handler
    rw [List.toList_data_toByteArray] at one two
    refine ⟨files, address, rest, entries, pos, lo, hi, found, loc, low, high, before, apart, after,
      fun f b len => emit_load64 m f 0 [] b 0 mem (by decide) len (by decide), ?_⟩
    rw [← one, ← two]
    exact ⟨child_patch, child_load⟩
  next => contradiction

#print axioms child_load
#print axioms child_patch
#print axioms ChildSegment.load

end LeanExe.X86.Slot
