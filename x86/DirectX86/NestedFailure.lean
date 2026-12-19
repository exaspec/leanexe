module

public import DirectX86.NestedCall

/-! An admitted function may fail inside its body. Recover the caller
without executing the normal result copy. Every byte of the external
vector is preserved, including word zero. -/

@[expose] public section

open X86 X86.User X86.Demo
namespace LeanExe.X86.Copy
open LeanExe.X86.Native LeanExe.X86.Dispatch LeanExe.X86.Slot
open LeanExe.X86.FrameEntry LeanExe.X86.Budget LeanExe.X86.Native.FrameContract

def Failure (X : Setting) (a : IntRegs) (v : MachineView) (target status p balance low sp : U64)
    (b : IntRegs) (w : MachineView) : Prop :=
  b.rip = target ∧ b.gpr.get .rsp = a.gpr.get .rsp + 8 ∧
    b.gpr.get .r12 = a.gpr.get .r12 ∧ b.gpr.get .r13 = a.gpr.get .r13 ∧
    b.gpr.get .rax = status ∧ Retains a b ∧ Field X w p balance ∧
    NestedMemory X low (sp.toNat + 16) p v w

def FailedBody (X : Setting) (a : IntRegs) (v : MachineView) (exit n : Nat)
    (low base status p balance : U64) (b : IntRegs) (w : MachineView) : Prop :=
  b.rip = pc exit 0 ∧ b.gpr.get .rsp = base ∧ b.gpr.get .r12 = a.gpr.get .r12 ∧
  b.gpr.get .rax = status ∧ Retains a b ∧ NestedMemory X low (base.toNat + 8*n) p v w ∧
  Field X w p balance

theorem invokeFailure {fn : Wasm.Function} {extra : Nat} {low status : U64}
    {X : Setting} {a : IntRegs} {v : MachineView} {start k n m size charge steps : Nat}
    {sp base p q balance : U64} {caller args scratch : Words}
    {guardBytes reserve body restore : List UInt8}
    (h : FrameContract fn extra size charge guardBytes reserve restore)
    (policy : restartSafe X.config) (enough : charge ≤ balance.toNat)
    (l : Layout X a v start k n m size sp base p q balance caller args scratch
      guardBytes reserve body restore)
    (checks : (List.range k).all checkArg = true) (params : k ≤ m) (room : k ≤ n)
    (below : stop start k body + 21 ≤ low.toNat) (depth : low.toNat ≤ base.toNat)
    (eval : ∀ b w,
      At X (start+38) (window k body) base n (placed scratch args k) (15*k) b w →
      b.gpr.get .r12 = a.gpr.get .rdi →
      Field X w p (balance - Bits.ofNat 64 charge) →
      Outside X base n (activeView v a sp p balance charge) w →
      Reaches X (FailedBody X b w (stop start k body) n low base status p
        (balance - Bits.ofNat 64 charge)) steps b w) :
    Reaches X (Failure X a v (caller 2).toBitVec status p balance low sp)
      (steps + 2*k + 14) a v := by
  have len : (restore.map UInt8.toBitVec).length = 21 := by rw [h.refund]; rfl
  have bound := l.codeField
  have stack := l.stack
  have sep := l.vectorStack
  have separate := l.entry.separate
  let P := fun (c : IntRegs) (u : MachineView) =>
    c.gpr.get .rax = status ∧ Retains a c ∧ NestedMemory X low (sp.toNat+16) p v u
  suffices run : ∀ b w,
      entered a v start size charge sp p balance b w →
      Field X w p (balance - Bits.ofNat 64 charge) →
      Cells X (start+17) (reserve.map UInt8.toBitVec) sp 3 (saved a caller) w →
      Reaches X (fun c u => P c u ∧ c.rip = pc (stop start k body) 0 ∧
        c.gpr.get .rsp = sp - Bits.ofNat 64 size ∧ c.gpr.get .r12 + 32 = p ∧
        Field X u p (balance - Bits.ofNat 64 charge) ∧
        Cells X (stop start k body) (restore.map UInt8.toBitVec) sp 3 (saved a caller) u)
        (steps + 2*k) b w by
    refine (h.call policy enough l.entry l.valid bound (P := P) run).mono ?_
    rintro b w ⟨rip, funds, rsp, r12, r13, c, u, ⟨rax, kept, mem⟩, rfl, regs, statusEq⟩
    refine ⟨rip, rsp, r12, r13, statusEq.trans rax, kept.restore regs, funds, mem.kernel, mem.trace, ?_⟩
    intro access loc bytes held range budget
    have apart : u.kernel.space.Apart := by rw [mem.kernel]; exact l.frame.apart
    exact (Outside.budget (p := p) apart balance).keep (mem.keep held range budget) budget
  rintro b _ ⟨rfl, rip, regs⟩ paid savedCells
  obtain ⟨frame, vector, exitCode⟩ := l.mapped len charge
  have rsp : b.gpr.get .rsp = base := by simp [regs, allocated, Table.get_set, l.alloc]
  have src : b.gpr.get .rsi = q := by simp [regs, allocated, Table.get_set, l.pointer]
  refine (arguments k checks params room vector ⟨rip, rsp, frame⟩
    (by omega) src _ rfl).bind (k := steps) ?_
  rintro c u ⟨atBody, keep, pre⟩
  have inst : c.gpr.get .r12 = a.gpr.get .rdi := by
    simp [keep .r12 (by decide) (by decide), regs, allocated, Table.get_set]
  refine (eval c u atBody inst (pre.field paid l.fieldFrame.symm) pre).mono ?_
  rintro d z ⟨ip, top, ctx, code, quiet, mem, field⟩
  have untouched := mem.pre pre depth (by omega)
  have savedExit : Cells X (stop start k body) (restore.map UInt8.toBitVec) sp 3
      (saved a caller) (activeView v a sp p balance charge) :=
    ⟨savedCells.apart, by omega, savedCells.aligned, savedCells.room, exitCode, savedCells.data⟩
  have intact := untouched.cells savedExit (by omega) (by omega) (.inr stack) separate.symm
  refine ⟨⟨code, ((Retains.allocate regs).trans keep.retains).trans quiet,
    untouched.kernel, untouched.trace, ?_⟩, ip, top.trans l.alloc.symm, ?_, field, intact⟩
  · intro access loc bytes held range budget
    have debit := Outside.budget (X := X) (p := p) l.frame.apart (balance - Bits.ofNat 64 charge)
    have saves := Outside.saves (X := X) (sp := sp) a
      (v := rewritten v p (balance - Bits.ofNat 64 charge)) l.frame.apart l.entry.cells.room
    exact untouched.keep (saves.keep (debit.keep held budget) (by omega)) (by omega) budget
  · rw [ctx, inst]
    exact l.entry.field

#print axioms invokeFailure

end LeanExe.X86.Copy
