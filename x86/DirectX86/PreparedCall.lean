module

public import DirectX86.CallSite
public import DirectX86.RegisterCall

/-! Turn pre-call permissions into the machine preconditions used by
both kinds of linked function proofs. -/

@[expose] public section

open X86 X86.User X86.Demo
namespace LeanExe.X86.Link
open LeanExe.X86.Slot LeanExe.X86.Dispatch

/-- Exactly the live regions before the CALL. The initial stack pointer
is one word higher than in MappedCall. -/
structure PreparedCall (exe : Disk) (pos len size n : Nat) (X : Setting) (a : IntRegs)
    (v : MachineView) (start m : Nat) (sp base p q balance : U64)
    (caller args scratch : Words) : Prop where
  rsp : a.gpr.get .rsp = sp + 24
  instanceLow : (a.gpr.get .rdi).toNat + 40 ≤ 2^47
  field : a.gpr.get .rdi + 32 = p
  pointer : a.gpr.get .rsi = q
  alloc : sp - Bits.ofNat 64 size = base
  funds : Budget.Field X v p balance
  saves : Cells X start (exe.codeSlice pos len) sp 3 caller v
  frame : Cells X start (exe.codeSlice pos len) base n scratch v
  vector : Cells X start (exe.codeSlice pos len) q m args v
  codeField : start + len ≤ p.toNat
  stack : base.toNat + 8*n ≤ sp.toNat
  fieldStack : p.toNat + 8 ≤ base.toNat ∨ sp.toNat + 24 ≤ p.toNat
  vectorField : q.toNat + 8*m ≤ p.toNat ∨ p.toNat + 8 ≤ q.toNat
  vectorStack : q.toNat + 8*m ≤ base.toNat ∨ sp.toNat + 24 ≤ q.toNat

variable {X : Setting} {a b : IntRegs} {v w : MachineView} {site start : Nat}
  {offset sp base p q balance low : U64} {code : List Byte} {caller args scratch tmp : Words}
  {exe : Disk} {pos len size n m extra : Nat}

def EnteredCall (X : Setting) (a : IntRegs) (v : MachineView)
    (sp : U64) (b : IntRegs) (w : MachineView) : Prop :=
  b.gpr = a.gpr.set .rsp (sp+16) ∧ Outside X sp 3 v w

theorem PreparedCall.enter (ready : PreparedCall exe pos len size n X a v start m sp base p q
    balance caller args scratch) (siteOp : DirectCall X a v site start offset code) :
    Reaches X (fun b w => EnteredCall X a v sp b w ∧
      MappedCall exe pos len size n X b w start m sp base p q balance
        (returnSlot caller site) args scratch) 1 a v := by
  refine (siteOp.enter ready.rsp ready.saves).mono ?_
  rintro b w ⟨rip, regs, _, saved, out⟩
  have stack := ready.stack
  have field := ready.fieldStack
  have vector := ready.vectorStack
  have before := ready.saves.before
  refine ⟨⟨regs, out⟩, rip, by simp [regs, Table.get_set], ?_, ?_, ?_, ?_, ready.alloc,
    out.field ready.funds (by omega), saved, out.cells ready.frame before (.inl stack),
    out.cells ready.vector before (by omega), ready.codeField, stack, field,
    ready.vectorField, vector⟩
  · exact siteOp.valid
  · simpa [regs, Table.get_set] using ready.instanceLow
  · simpa [regs, Table.get_set] using ready.field
  · simpa [regs, Table.get_set] using ready.pointer

theorem Temporaries.enter (temp : Temporaries exe pos len extra X v start m sp base p q low tmp)
    (ready : PreparedCall exe pos len size n X a v start m sp base p q balance caller args scratch)
    (h : EnteredCall X a v sp b w) :
    Temporaries exe pos len extra X w start m sp base p q low tmp := by
  have := ready.stack
  have := temp.adjacent
  exact ⟨h.2.cells temp.cells ready.saves.before (by omega), temp.adjacent, temp.field, temp.vector⟩

#print axioms PreparedCall.enter
#print axioms Temporaries.enter

end LeanExe.X86.Link
