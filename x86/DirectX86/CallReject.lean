module

public import DirectX86.CallFile

/-! A rejected call returns before the first budget write. In particular
this path is independent of how a processor handles a late store fault. -/

@[expose] public section

open X86 X86.User X86.Demo
namespace LeanExe.X86.Link
open LeanExe.X86.Dispatch LeanExe.X86.Slot

theorem MappedCall.reject {exe : Disk} {pos len size n start m charge : Nat}
    {X : Setting} {a : IntRegs} {v : MachineView} {sp base p q balance : U64}
    {caller args scratch : Words}
    (h : MappedCall exe pos len size n X a v start m sp base p q balance caller args scratch)
    (fit : 17 ≤ len)
    (guarded : Budget.Guards charge (exe.codeSlice pos 17))
    (short : balance.toNat < charge) :
    Reaches X (fun b w =>
      w = v ∧ b.rip = (caller 2).toBitVec ∧
      b.gpr = (a.gpr.set .rax 4).set .rsp (a.gpr.get .rsp + 8)) 5 a v := by
  have atSlot : p.toNat = (a.gpr.get .rdi).toNat + 32 := by
    rw [← h.field]
    simp [BitVec.toNat_add]
    have fits := h.instanceLow
    change BitVec.toNat (a.gpr.get .rdi) + 40 ≤ 2 ^ 47 at fits
    omega
  have align := h.funds.aligned
  have low := h.funds.low
  have bound := h.codeField
  have top : addr sp 2 = a.gpr.get .rsp := h.rsp.symm
  have ret := h.saves.data 2 (by decide) .read (.inl rfl)
  obtain ⟨al, lt⟩ := h.saves.limits (i := 2) (by decide)
  rw [top] at ret al lt
  have path := guarded X v a start balance (caller 2).toBitVec h.rip (by omega)
    (Disk.cells h.saves 0 17 fit).text h.instanceLow (by omega) (atSlot ▸ h.funds.read)
    (fun _ => ⟨al, lt, ret, h.valid⟩)
  rw [ite_eq_left short] at path
  refine path.mono fun b w result => ?_
  simp only [Budget.Outcome, ite_eq_left short] at result
  exact ⟨result.1, result.2.2⟩

#print axioms MappedCall.reject

end LeanExe.X86.Link
