module

public import DirectX86.StaticPlace

@[expose] public section

open X86 X86.User X86.Demo
namespace LeanExe.X86.StaticSum
open Dispatch Execution Link Verified.Wasi

variable {e : Disk} {im : Native.Image} {X : Setting} {top : Nat} {x y : Machine}

theorem Launch.installed (run : Launch e X top x) (disk : Layout e im) :
    Execution.Installed X (initialized top x) (site top) im := by
  obtain ⟨off, mapped, eq⟩ := disk.text
  have code := run.mapped.exec _ _ _ mapped
  rw [← eq] at code
  have sep : clear (bootWrites top) ⟨guest, (im.code.data.toList.map UInt8.toBitVec).length⟩ := by
    rw [List.length_map, Array.length_toList, show im.code.data.size = guestSize from disk.length]
    have room := run.stack.room
    intro i inside
    change 0x401140 ≤ i ∧ i < 0x401140 + guestSize at inside
    unfold guestSize at inside
    change ¬(top-8 ≤ i ∨ i = 0x41b5e0 ∨ i = 0x41b5e0+1)
    omega
  exact run.writes.keep code sep

theorem Launch.frame (run : Launch e X top x) (i : Nat)
    (fits : (site top).stackLow + 8*(i+1) ≤ top) :
    ∃ w, word X (initialized top x) ((site top).stackLow+8*i) w := by
  have al := run.stack.aligned
  have pos : (site top).stackLow % 8 = 0 := run.stack.alignedLow
  obtain ⟨w, slot⟩ := run.slots ((site top).stackLow+8*i) (by omega) (by omega) (by omega)
  exact word.refresh (w := initialized top x) slot rfl

theorem BootMemory.returnPtr {v : MachineView} (m : BootMemory X top v) (s : Stack top) :
    word X (called (filled v) top) (top-8) (pc base 0x116) := by
  obtain ⟨w, slot⟩ := m.save
  have room := s.room
  have sep : dataAddr + 2 ≤ top-8 := by change 0x41b5e0+2 ≤ top-8; omega
  have ptr := mapped.keep (p := dataAddr) (ys := [0x30, 0x0a]) slot m.apart (.inr sep)
  have len : (pc base 0x116).toBytes.length = w.toBytes.length := by
    rw [Encode.length_toBytes, Encode.length_toBytes]
  have kept := mapped.put ptr m.apart len
  exact kept

theorem Launch.returnPtr (run : Launch e X top x) (disk : Layout e im) :
    word X (initialized top x) (top-8) (pc base 0x116) :=
  ((run.bootMemory disk).push run.stack (x.a.gpr.get .rbp)).returnPtr run.stack

theorem Launch.ready {α : Type} (run : Launch e X top x) (disk : Layout e im)
    (arrived : atGuest top x y) (z : Observed α) :
    Ready sum im 23 X (site top) [] (initial z) y.a y.v := by
  have mem : y.v = initialized top x := arrived.1.1
  have regs := arrived.1.2
  have room := run.stack.room
  rw [mem]
  refine ⟨⟨run.stack.placed disk, run.mapped.apart, run.policy, run.cpu,
    run.installed disk, ?_, regs.df, regs.inst, regs.vector, run.returnPtr disk, run.frame,
    ⟨_, start_signature, trivial, Nat.le_refl _⟩, ⟨show 0+8*0 ≤ 2^47 by decide, by simp⟩, ?_,
    run.data disk z⟩, startOffset, disk.target, regs.rip⟩
  · rw [regs.rsp, run.stack.pointer.2]
    change top-8+8 = top
    omega
  · intro i lt
    exact False.elim (Nat.not_lt_zero _ lt)

#print axioms Launch.ready

end LeanExe.X86.StaticSum
