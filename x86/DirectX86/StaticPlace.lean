module

public import DirectX86.StaticMemory

@[expose] public section

open X86 X86.User X86.Demo
namespace LeanExe.X86.StaticSum
open Dispatch Execution Link

variable {e : Disk} {im : Native.Image} {X : Setting} {top : Nat} {x y : Machine}

theorem Stack.placed (s : Stack top) (disk : Layout e im) : Placed (site top) sum im := by
  have room := s.room
  have low := s.low
  have al := s.aligned
  have r : (site top).stack :: (site top).args :: (site top).instancePtr.regions sum =
      [⟨top-stackUse-8, stackUse+8⟩, ⟨0, 0⟩, ⟨0x41a540, 48⟩, ⟨0x41a5c0, 32⟩,
       ⟨0x41a5e0, 0xffff0000⟩] := by
    unfold Instance.regions
    rw [globals_length, cap]
    have eq : (site top).stack = ⟨top-stackUse-8, stackUse+8⟩ := by
      change Region.mk (top-stackUse-8) (top-(top-stackUse-8)) = _
      rw [show top-(top-stackUse-8) = stackUse+8 by omega]
    rw [eq]
    rfl
  have g : (site top).code = 0x401140 := rfl
  constructor
  · rw [Site.regions, r, g, disk.length, guestSize]
    simp only [List.pairwise_cons, List.Pairwise.nil, List.forall_mem_cons,
      List.not_mem_nil, false_implies, implies_true, and_true, Region.apart]
    repeat' apply And.intro
    all_goals omega
  · rw [Site.regions, r, g, disk.length, guestSize]
    simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    omega
  · have := s.alignedLow
    rw [r]
    simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    omega
  · rw [r, g, disk.length, guestSize]
    simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    omega
  · exact al
  · change top-stackUse-8+8 ≤ top
    omega
  · exact (show (pc base 0x116).toNat < 2^47 by decide)
  · intro _
    exact ⟨show layout.dispatch ≠ 0 by decide, show layout.dispatch.toNat < 2^47 by decide,
      .inl (show layout.dispatch.toNat < guest by decide)⟩

#print axioms Stack.placed

end LeanExe.X86.StaticSum
