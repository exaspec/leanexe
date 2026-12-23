module

public import DirectX86.CallerState
public import DirectX86.CallMemory

/-! Track the exact write footprint of a complete successful invocation,
including budget debit and refund, two saves, scratch and one result. -/

@[expose] public section

open X86 X86.User X86.Demo
namespace LeanExe.X86.Slot
open LeanExe.X86.Dispatch LeanExe.X86.Native LeanExe.X86.Budget

variable {X : Setting} {low sp p q balance : U64} {v w u : MachineView}
    {n charge : Nat} {a : IntRegs}

theorem CallerMemory.call (apart : v.kernel.space.Apart) (room : sp.toNat + 24 < 2^47)
    (fits : low.toNat + 8*n ≤ sp.toNat)
    (scratch : Outside X low n (FrameContract.activeView v a sp p balance charge) u)
    (result : Outside X q 1 u w) : CallerMemory X low sp p q v w := by
  have debit := Outside.budget (X := X) (p := p) apart (balance - Bits.ofNat 64 charge)
  have saves := Outside.saves (X := X) (sp := sp) a
    (v := rewritten v p (balance - Bits.ofNat 64 charge)) apart room
  intro access loc bytes held stack field vector
  exact result.keep (scratch.keep (saves.keep (debit.keep held field) (by omega)) (by omega)) vector

theorem CallerMemory.refund (h : CallerMemory X low sp p q v w)
    (apart : w.kernel.space.Apart) (balance : U64) :
    CallerMemory X low sp p q v (rewritten w p balance) := by
  intro access loc bytes held stack field vector
  exact (Outside.budget (p := p) apart balance).keep (h held stack field vector) field

theorem Retains.allocate {b : IntRegs} {size : Nat}
    (h : b.gpr = allocated ((a.gpr.set .rax (Bits.ofNat 64 charge)).set .rsp sp) size) :
    Retains a b := by
  rintro g (rfl | rfl | rfl | rfl) <;> simp [h, allocated, Table.get_set]

theorem Retains.restore {b c : IntRegs} (h : Retains a b)
    (restore : c.gpr = FrameContract.returned a b.gpr) : Retains a c := by
  intro g hg
  rw [← h g hg]
  rcases hg with rfl | rfl | rfl | rfl <;> simp [restore, FrameContract.returned, Table.get_set]

#print axioms CallerMemory.call
#print axioms CallerMemory.refund

end LeanExe.X86.Slot
