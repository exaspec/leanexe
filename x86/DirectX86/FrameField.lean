module

public import DirectX86.FrameAdjust
public import DirectX86.FrameBudget
public import DirectX86.FrameSave

/-! Keep the budget word separate from code and caller cells.
Updating either region preserves the other one. -/

@[expose] public section

open X86 X86.User X86.Demo
namespace LeanExe.X86.Budget
open LeanExe.X86.Dispatch LeanExe.X86.Slot

structure Field (X : Setting) (v : MachineView) (p balance : U64) : Prop where
  aligned : p.toNat % 8 = 0
  low : p.toNat < 2^47
  read : PointsTo v.kernel.space X.footprint v.mem .read p.toNat balance.toBytes
  write : PointsTo v.kernel.space X.footprint v.mem .write p.toNat balance.toBytes

def rewritten (v : MachineView) (p amount : U64) : MachineView :=
  { v with mem := v.kernel.space.store v.mem p.toNat amount.toBytes }

variable {X : Setting} {v : MachineView} {p balance sp : U64}
    {start i n : Nat} {code : List Byte} {ws : Words}

theorem Field.replace (f : Field X v p balance) (apart : v.kernel.space.Apart) (new : U64) :
    Field X (rewritten v p new) p new := by
  have next (k : AccessKind)
      (old : PointsTo v.kernel.space X.footprint v.mem k p.toNat balance.toBytes) :
      PointsTo v.kernel.space X.footprint (rewritten v p new).mem k p.toNat new.toBytes := by
    have h := old.store (bytes := new.toBytes) f.write apart (Nat.le_refl _)
    rw [show new.toBytes.length = 8 by rfl, show balance.toBytes.drop 8 = [] by rfl,
      List.append_nil] at h
    exact h
  exact ⟨f.aligned, f.low, next _ f.read, next _ f.write⟩

theorem Field.afterSlot (f : Field X v p balance) (apart : v.kernel.space.Apart)
    (sep : p.toNat + 8 ≤ (addr sp i).toNat ∨ (addr sp i).toNat + 8 ≤ p.toNat) (x : UInt64) :
    Field X (updated v sp i x) p balance :=
  ⟨f.aligned, f.low, f.read.store_outside apart sep, f.write.store_outside apart sep⟩

theorem preserve (c : Cells X start code sp n ws v)
    (before : start + code.length ≤ p.toNat) (separate : p.toNat + 8 ≤ sp.toNat ∨ sp.toNat + 8*n ≤ p.toNat)
    (new : U64) : Cells X start code sp n ws (rewritten v p new) := by
  refine ⟨c.apart, c.before, c.aligned, c.room, c.text.store_outside c.apart (.inl before), ?_⟩
  intro j lt kind access
  refine (c.data j lt kind access).store_outside c.apart ?_
  change (addr sp j).toNat + 8 ≤ p.toNat ∨ p.toNat + 8 ≤ (addr sp j).toNat
  rw [c.address lt]
  omega

#print axioms Field.replace
#print axioms Field.afterSlot
#print axioms preserve

end LeanExe.X86.Budget
