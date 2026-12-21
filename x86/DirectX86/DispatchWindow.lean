module

public import DirectX86.DispatchScratch

@[expose] public section

open X86 X86.Insn X86.User X86.User.WpEnv X86.Demo
namespace LeanExe.X86.StaticSum
open Dispatch Loop Execution

set_option maxRecDepth 12000

variable {X : Setting} {s : Site} {start a : IntRegs} {v : MachineView}
    {idx : Nat} {fd : UInt32} {mem : Wasm.Mem}

abbrev allowed (idx : Nat) (mem : Wasm.Mem) :=
  inMemory mem ∧ safeRead idx (mem.read32 0) (mem.read32 4)

def checked (s : Site) (start : IntRegs) (v : MachineView) (idx : Nat)
    (fd : UInt32) (mem : Wasm.Mem) (b : IntRegs) (w : MachineView) : Prop :=
  w = v ∧ if allowed idx mem then
    b.rip = pc base 0xa6 ∧ TransferRegs s start idx fd (mem.read32 0) (mem.read32 4) b
  else b.rip = pc base 0xe9 ∧ Saved start b

theorem checkWindow (code : HostCode X v) (input : IOArgs s start idx fd a)
    (rip : a.rip = pc base 0x6a) (fixed : s.instancePtr = layout) (which : idx ≤ 1)
    (limit : mem.pages ≤ 65535)
    (field : word X v (layout.base.toNat+8) (Bits.ofNat 64 mem.pages))
    (heap : Heap X v layout.heap.toNat heapSize mem) :
    Path X (checked s start v idx fd mem) a v := by
  refine (checkPages code input rip fixed limit field).bind ?_
  rintro b _ ⟨rfl, args, ax, at₁⟩
  by_cases empty : mem.pages = 0
  · have bad : ¬allowed idx mem := fun h => ((inMemory_iff limit).mp h.1).1 empty
    rw [ite_eq_left empty] at at₁
    exact .done ⟨rfl, by rw [ite_eq_right bad]; exact ⟨at₁, args.toSaved⟩⟩
  rw [ite_eq_right empty] at at₁
  refine (checkSize code args at₁ ax limit heap).bind ?_
  rintro b _ ⟨rfl, args, at₂⟩
  split at at₂
  next short =>
    have bad : ¬allowed idx mem := fun h => (Nat.not_le.mpr short) h.1.2.1
    exact .done ⟨rfl, by rw [ite_eq_right bad]; exact ⟨at₂, args.toSaved⟩⟩
  next long =>
    have ok := (inMemory_iff limit).mpr ⟨empty, Nat.le_of_not_lt long⟩
    refine (checkScratch code at₂ args which).bind ?_
    rintro b _ ⟨rfl, args, at₃⟩
    refine .done ⟨rfl, ?_⟩
    split at at₃
    next safe =>
      rw [ite_eq_left (show allowed idx mem from ⟨ok, safe⟩)]
      exact ⟨at₃, args⟩
    next bad =>
      rw [ite_eq_right (show ¬allowed idx mem from fun h => bad h.2)]
      exact ⟨at₃, args.toSaved⟩

#print axioms checkWindow

end LeanExe.X86.StaticSum
