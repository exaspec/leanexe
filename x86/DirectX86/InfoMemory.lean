module

public import DirectX86.InfoBounds
public import DirectX86.InstanceState

@[expose] public section

namespace LeanExe.X86.Native.Object.Info

open Wasm Execution

abbrev initial {α : Type} (m : Wasm.Module) (z : α) := @Wasm.Module.initialStore α ⟨z⟩ m

def copyAt (i : Nat) (old : UInt8) (s : Segment) : UInt8 :=
  if i < s.1 then old else s.2[i-s.1]?.getD old

def Contents.byte (c : Contents) (i : Nat) : UInt8 := c.segments.foldl (copyAt i) 0

private def applySegment (acc : Mem) (seg : DataSegment) : Mem :=
  match seg.offset with
  | some off =>
    if seg.memIdx = 0 && seg.offsetExpr.isEmpty then
      if off.toNat + seg.bytes.length ≤ acc.pages * 65536 then
        acc.writeBytes off.toNat seg.bytes
      else acc
    else acc
  | none => acc

variable {α : Type} {m : Wasm.Module} {im : Image} {c : Contents}

private theorem initial_mem (m : Wasm.Module) (z : α) :
    (initial m z).mem = (memory m).data.foldl applySegment (Mem.empty (memory m).pagesMin.toNat) := by
  unfold initial Wasm.Module.initialStore memory
  cases m.memory <;> rfl

theorem copyAt_eq (i : Nat) (mem : Mem) (off : Nat) (bs : Bytes) :
    copyAt i (mem.bytes i) (off, bs) = (mem.writeBytes off bs).bytes i := by
  simp only [copyAt, Mem.writeBytes]
  by_cases low : i < off
  · rw [ite_eq_left low, dite_eq_right (by omega)]
  rw [ite_eq_right low]
  by_cases high : i < off + bs.length
  · rw [dite_eq_left (by omega), List.getElem?_eq_getElem (by omega)]
    rfl
  rw [dite_eq_right (by omega), List.getElem?_eq_none (by omega)]
  rfl

private theorem segment_fold {pages : Nat} {ds : List DataSegment} {ss : List Segment}
    (rel : List.Forall₂ (Active pages) ds ss) {mem : Mem} (hp : mem.pages = pages) :
    (ds.foldl applySegment mem).pages = pages ∧
    ∀ i, (ds.foldl applySegment mem).bytes i = ss.foldl (copyAt i) (mem.bytes i) := by
  induction rel generalizing mem with
  | nil => exact ⟨hp, fun _ => rfl⟩
  | @cons seg ds s ss act _ ih =>
    obtain ⟨off, atOff, idx, noExpr, rfl, limit⟩ := act
    have step : applySegment mem seg = mem.writeBytes off.toNat seg.bytes := by
      simp [applySegment, atOff, idx, noExpr, hp, limit]
    rw [List.foldl_cons, step]
    obtain ⟨valid, bytes⟩ := ih (mem := mem.writeBytes off.toNat seg.bytes) hp
    exact ⟨valid, fun i => by rw [bytes, List.foldl_cons, copyAt_eq]⟩

theorem Describes.initial_memory (h : Describes m im c) (z : α) :
    (initial m z).mem.pages = c.pages ∧ (initial m z).mem.bytes = c.byte := by
  rw [initial_mem]
  obtain ⟨pages, bs⟩ := segment_fold h.segments
    (mem := Mem.empty (memory m).pagesMin.toNat) h.pages.symm
  exact ⟨pages, funext bs⟩

theorem Contents.Fits.zero (h : c.Fits) {i : Nat} (after : 65536 * c.pages ≤ i) :
    c.byte i = 0 := by
  have keep (ss : List Segment) (ok : ∀ s ∈ ss, s.1 + s.2.length ≤ c.pages*65536) :
      ss.foldl (copyAt i) 0 = 0 := by
    induction ss with
    | nil => rfl
    | cons s ss ih =>
      have limit := ok _ List.mem_cons_self
      have unchanged : copyAt i 0 s = 0 := by
        rw [copyAt, ite_eq_right (by omega), List.getElem?_eq_none (by omega)]
        rfl
      rw [List.foldl_cons, unchanged]
      exact ih fun x hx => ok x (List.mem_cons_of_mem _ hx)
  exact keep c.segments h.segments

theorem Describes.capacity (h : Describes m im c) : c.cap = Execution.capacity m := by
  have max := h.limits.2
  rw [h.cap] at max ⊢
  unfold memory at max ⊢
  unfold Execution.capacity Wasm.Module.memoryCap
  cases hmem : m.memory with
  | none => rfl
  | some d =>
    rw [hmem] at max
    simp only [Option.getD_some] at max ⊢
    cases hd : d.pagesMax with
    | none => rfl
    | some n =>
      rw [hd] at max
      exact (Nat.min_eq_left max).symm

#print axioms Describes.initial_memory

end LeanExe.X86.Native.Object.Info
