module

public import DirectX86.Writes

@[expose] public section

open X86 X86.User X86.Demo

namespace LeanExe.X86.Execution
open Dispatch Slot

def Site.context (s : Site) : Region := ⟨s.instancePtr.base.toNat, 48⟩
def Site.globals (s : Site) (m : Wasm.Module) : Region := ⟨s.instancePtr.globals.toNat, 8*m.globals.length⟩
def Site.heap (s : Site) (m : Wasm.Module) : Region := ⟨s.instancePtr.heap.toNat, 65536 * capacity m⟩
def Site.data (s : Site) (m : Wasm.Module) := s.stack :: s.args :: s.instancePtr.regions m

def Site.owned (s : Site) (m : Wasm.Module) (i : Nat) :=
  ∃ r ∈ s.data m, r.contains i

def Site.debit (s : Site) : Region := ⟨s.instancePtr.base.toNat + 32, 8⟩

def Site.localByte (s : Site) (i : Nat) := s.stack.contains i ∨ s.debit.contains i

variable {α : Type} {s : Site} {m : Wasm.Module} {im : Native.Image} {i : Nat}
  {r a b : Region} {X : Setting} {v w : MachineView}

theorem Region.apart.symm (h : a.apart b) : b.apart a := by
  unfold Region.apart at *
  omega

theorem Region.apart.exclude (h : a.apart b) (inside : a.contains i) : ¬ b.contains i := by
  unfold Region.apart at h
  unfold Region.contains at *
  omega

theorem Placed.separate (h : Placed s m im) :
    List.Pairwise Region.apart [s.stack, s.args, s.context, s.globals m, s.heap m] :=
  (List.pairwise_cons.mp h.apart).2

theorem Placed.stack (h : Placed s m im) (mem : r ∈ [s.args, s.context, s.globals m, s.heap m]) :
    s.stack.apart r := (List.pairwise_cons.mp h.separate).1 r mem

theorem Placed.args (h : Placed s m im) (mem : r ∈ [s.context, s.globals m, s.heap m]) :
    s.args.apart r := (List.pairwise_cons.mp (List.pairwise_cons.mp h.separate).2).1 r mem

theorem Placed.context (h : Placed s m im) (mem : r ∈ [s.globals m, s.heap m]) :
    s.context.apart r :=
  (List.pairwise_cons.mp (List.pairwise_cons.mp (List.pairwise_cons.mp h.separate).2).2).1 r mem

theorem Placed.heap (h : Placed s m im) : (s.globals m).apart (s.heap m) := by
  have sep := h.separate
  simp only [List.pairwise_cons, List.forall_mem_cons] at sep
  exact sep.2.2.2.1.1

theorem Placed.top (h : Placed s m im) : s.stackTop < 2^47 := by
  have low : s.stackLow + (s.stackTop-s.stackLow) < 2^47 :=
    h.low s.stack (by simp [Site.regions])
  omega

theorem Placed.nonempty (h : Placed s m im) : s.stack.size ≠ 0 := by
  have := h.room
  simp only [Site.stack]
  omega

theorem Placed.floor (h : Placed s m im) : s.stackLow % 8 = 0 :=
  h.aligned s.stack List.mem_cons_self h.nonempty

theorem Placed.instance_low (h : Placed s m im) :
    s.instancePtr.base.toNat + 48 < 2^47 :=
  h.low s.context (by simp [Site.regions, Site.context, Instance.regions])

theorem Placed.instance_align (h : Placed s m im) :
    s.instancePtr.base.toNat % 8 = 0 :=
  h.aligned s.context (by simp [Site.context, Instance.regions]) (by simp [Site.context])

theorem Placed.before_stack (h : Placed s m im) : s.code + im.code.size ≤ s.stackLow :=
  h.afterCode s.stack List.mem_cons_self h.nonempty

theorem Placed.before_instance (h : Placed s m im) :
    s.code + im.code.size ≤ s.instancePtr.base.toNat :=
  h.afterCode s.context (by simp [Site.context, Instance.regions]) (by simp [Site.context])

theorem Site.in_context (h : s.debit.contains i) : s.context.contains i := by
  simp only [Site.debit, Site.context, Region.contains] at *
  omega

theorem Site.owns_local (h : s.localByte i) : s.owned m i := by
  rcases h with stack | p
  · exact ⟨s.stack, List.mem_cons_self, stack⟩
  · exact ⟨s.context, by simp [data, Instance.regions, context], Site.in_context p⟩

theorem Placed.text (h : Placed s m im) : clear (s.owned m) ⟨s.code, im.code.size⟩ := by
  rintro i inside ⟨r, mem, atByte⟩
  have before := h.afterCode r mem (by unfold Region.contains at atByte; omega)
  simp only [Region.contains] at inside atByte
  omega

theorem Writes.kept {h : Host α} (change : Writes X (s.owned m) v w) : Kept m X s h v w := by
  intro k addr bs held _ other
  refine change.keep held ?_
  rintro i mem ⟨r, member, inside⟩
  exact (other r member).exclude mem inside

theorem Writes.installed (change : Writes X (s.owned m) v w)
    (placed : Placed s m im) (text : Installed X v s im) : Installed X w s im := by
  apply change.keep text
  simpa only [List.length_map, Array.length_toList, ByteArray.size] using placed.text

#print axioms Writes.kept
#print axioms Writes.installed

end LeanExe.X86.Execution
