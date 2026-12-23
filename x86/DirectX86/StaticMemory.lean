module

public import DirectX86.StaticState

@[expose] public section

open X86 X86.User X86.Demo
namespace LeanExe.X86.StaticSum
open Dispatch Execution Link Verified.Wasi

def initialized (top : Nat) (x : Machine) :=
  called (filled (pushed x.v top (x.a.gpr.get .rbp))) top

def bootWrites (top i : Nat) := top-8 ≤ i ∨ i = dataAddr ∨ i = dataAddr+1

variable {e : Disk} {im : Native.Image} {X : Setting} {top : Nat} {x : Machine}

theorem Launch.writes (run : Launch e X top x) :
    Writes X (bootWrites top) x.v (initialized top x) := by
  unfold initialized pushed filled called
  have sep := run.mapped.apart
  refine (Writes.put sep ?_).trans ((Writes.put (by exact sep) ?_).trans (Writes.put (by exact sep) ?_))
  · intro i ge _
    exact .inl (by omega)
  · intro i ge lt
    change i < dataAddr + 2 at lt
    exact .inr (by omega)
  · exact fun _ h _ => .inl h

theorem Launch.literal (run : Launch e X top x) (disk : Layout e im) :
    Execution.mapped X (initialized top x) dataAddr [0x30, 0x0a] := by
  have boot := (run.bootMemory disk).push run.stack (x.a.gpr.get .rbp)
  have set : Execution.mapped X (filled (pushed x.v top (x.a.gpr.get .rbp))) dataAddr [0x30, 0x0a] :=
    mapped.put boot.literal boot.apart rfl
  have room := run.stack.room
  exact mapped.keep set boot.apart (.inl (by change 0x41b5e0+2 ≤ top-8; omega))

theorem Launch.bytes (run : Launch e X top x) (disk : Layout e im)
    (i : Nat) (lt : i < heapSize) :
    Execution.mapped X (initialized top x) (layout.heap.toNat+i) [(initialMemory.bytes i).toBitVec] := by
  have set := run.literal disk
  by_cases h : i = 4096 ∨ i = 4097
  · rcases h with rfl | rfl
    · exact fun k ok => (set k ok).left (more := [0xa])
    · exact fun k ok => (set k ok).tail
  have eq : initialMemory.bytes i = 0 := by
    unfold initialMemory Wasm.Mem.writeBytes
    simp only [List.length_cons, List.length_nil]
    rw [dite_eq_right (by omega)]
    rfl
  rw [eq]
  intro k ok
  refine run.writes.keep (run.mapped.clear _ _ disk.bss _ lt k ok) ?_
  have after := run.stack.after
  intro j mem
  change layout.heap.toNat+i ≤ j ∧ j < layout.heap.toNat+i+1 at mem
  unfold bootWrites dataAddr
  omega

private theorem globals_at {v : MachineView}
    (held : ∀ i w, initialGlobals[i]? = some w → word X v (layout.globals.toNat+8*i) w)
    (i : Nat) (value : Wasm.Value) (found : globalValues[i]? = some value) :
    ∃ w, Represents w value ∧ word X v (layout.globals.toNat+8*i) w := by
  have lt := (List.getElem?_eq_some_iff.mp found).1
  change i < 4 at lt
  obtain rfl | rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
  all_goals cases found
  · exact ⟨4104, rfl, held _ _ rfl⟩
  all_goals exact ⟨0, rfl, held _ _ rfl⟩

theorem Launch.data {α : Type} (run : Launch e X top x) (disk : Layout e im) (z : Observed α) :
    Data sum X layout (initial z) (initialized top x) (Bits.ofNat 64 budget) := by
  have room := run.stack.room
  have addr : dataAddr = 0x41b5e0 := rfl
  have words (i : Nat) (w : U64) (h : headerWords[i]? = some w) :
      word X (initialized top x) (layout.base.toNat+8*i) w := by
    have lt := (List.getElem?_eq_some_iff.mp h).1
    change i < 6 at lt
    refine run.writes.word (run.mapped.words disk.instanceData h) ?_
    intro j mem
    change 0x41a540+8*i ≤ j ∧ j < 0x41a540+8*i+8 at mem
    unfold bootWrites
    omega
  refine ⟨shape z, words 0 _ rfl, ?_, ?_, words 3 _ rfl, words 4 _ rfl, words 5 _ rfl, ?_, ?_⟩
  · rw [memory_eq]
    exact words 1 _ rfl
  · rw [cap]
    exact words 2 _ rfl
  · rw [globals_eq]
    apply globals_at
    intro i w found
    have lt := (List.getElem?_eq_some_iff.mp found).1
    change i < 4 at lt
    refine run.writes.word (run.mapped.words disk.globals found) ?_
    intro j mem
    change 0x41a5c0+8*i ≤ j ∧ j < 0x41a5c0+8*i+8 at mem
    unfold bootWrites
    omega
  · rw [cap, memory_eq]
    exact run.bytes disk

#print axioms Launch.data

end LeanExe.X86.StaticSum
