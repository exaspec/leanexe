module

public import DirectX86.FrameCall
public import DirectX86.CopyWindow

/-! Transport caller-owned regions across frame entry, evaluation
and return, without fixing the order of the instance and stack. -/

@[expose] public section

open X86 X86.User X86.Demo
namespace LeanExe.X86.Slot
open LeanExe.X86.Dispatch LeanExe.X86.FrameEntry LeanExe.X86.Budget

variable {X : Setting} {base p sp balance : U64} {n : Nat} {v w : MachineView}

theorem Outside.field (h : Outside X sp n v w) (f : Field X v p balance)
    (sep : p.toNat + 8 ≤ sp.toNat ∨ sp.toNat + 8*n ≤ p.toNat) :
    Field X w p balance :=
  ⟨f.aligned, f.low, h.keep f.read sep, h.keep f.write sep⟩

theorem Outside.budget (apart : v.kernel.space.Apart) (new : U64) :
    Outside X p 1 v (rewritten v p new) := by
  refine ⟨rfl, rfl, ?_⟩
  intro k a bytes held sep
  exact held.store_outside apart sep

theorem Outside.saves (a : IntRegs) (apart : v.kernel.space.Apart)
    (room : sp.toNat + 24 < 2^47) : Outside X sp 2 v (savedView v sp a) := by
  have first : (addr sp 0).toNat = sp.toNat := by simp [addr, disp, Bits.ofNat]
  have next : (addr sp 1).toNat = sp.toNat + 8 := by
    change BitVec.toNat sp + 24 < 2^47 at room
    simp [addr, disp, Bits.ofNat, BitVec.toNat_add]
    omega
  refine ⟨rfl, rfl, ?_⟩
  intro k q bytes held sep
  change PointsTo v.kernel.space X.footprint
    (v.kernel.space.store (v.kernel.space.store v.mem (addr sp 1).toNat
      (a.gpr.get .r12).toBytes) (addr sp 0).toNat (a.gpr.get .r13).toBytes) k q bytes
  refine (held.store_outside apart ?_).store_outside apart ?_
  · change q + bytes.length ≤ (addr sp 1).toNat ∨ (addr sp 1).toNat + 8 ≤ q
    omega
  · change q + bytes.length ≤ (addr sp 0).toNat ∨ (addr sp 0).toNat + 8 ≤ q
    omega

theorem Outside.entryCells {start m : Nat} {a : IntRegs} {code : List Byte}
    {ws : Words} {charge : Nat}
    (old : Cells X start code base m ws v) (room : sp.toNat + 24 < 2^47)
    (lowP : start + code.length ≤ p.toNat) (lowSp : start + code.length ≤ sp.toNat)
    (sepP : base.toNat + 8*m ≤ p.toNat ∨ p.toNat + 8 ≤ base.toNat)
    (sepSp : base.toNat + 8*m ≤ sp.toNat ∨ sp.toNat + 16 ≤ base.toNat) :
    Cells X start code base m ws (Native.FrameContract.activeView v a sp p balance charge) := by
  have changed := (Outside.budget (p := p) old.apart (balance - Bits.ofNat 64 charge)).cells
    old lowP sepP
  exact (Outside.saves a changed.apart room).cells changed lowSp sepSp

#print axioms Outside.entryCells

end LeanExe.X86.Slot
