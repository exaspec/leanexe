module

public import DirectX86.Syscall
public import DirectX86.MachineCycle

@[expose] public section

open X86 X86.Insn X86.User X86.User.WpEnv X86.Demo
namespace LeanExe.X86.StaticSum
open Dispatch Loop Execution

set_option maxRecDepth 12000

variable {X : Setting} {x : Machine} {p next : U64} {op : Operation} {status : Bits 32}

/-- SYSCALL has transferred control to the kernel. -/
def ToKernel (X : Setting) (x : Machine) (next : U64) (args : Regs → Prop) :=
  Execution.Cycle X x fun r u y =>
    y.saved = r ∧ y.mem = x.v.mem ∧ SyscallEntry r u ∧
      u.gpr.get .rcx = next ∧ args u ∧ Plain (syscallContext r u) ∧
      ∃ r11, agrees { (x.a.set .rcx next).set .r11 r11 with rip := next } x.f (syscallContext r u)

theorem KernelEntry.cycle (fetch : KernelEntry X x.a x.v next) (args : Regs → Prop)
    (ready : ∀ u : Regs, (∀ g, g ≠ .rcx → g ≠ .r11 → u.gpr.get g = x.a.gpr.get g) → args u) :
    ToKernel X x next args := by
  intro onFault j r s o same restart
  obtain ⟨a,v,f⟩ := x
  obtain ⟨regs,vec⟩ := same
  dsimp only at regs vec
  subst a f
  cases fetch.next
  refine WpEnv.Wp.cycle (s := s) (Q := _) (fetch.inSubset _ o rfl) rfl o rfl
    fetch.low fetch.code (fetch.decodes j) restart ?_
  refine .systemCall (o.fetched _) fun _ _ _ =>
    ⟨masked_tf _ o.user.noStep,rfl,rfl,o.called,rfl,ready _ ?_,
      {o.user with},_,rfl,rfl⟩
  intro g ne nc
  simp [kernelEntry,Table.get_set,ne,nc,intRegs,User.fetched]

def RequestAt (op : Operation) (p : U64) (u : Regs) :=
  u.gpr.get .rax = Bits.ofNat 64 op.number ∧ u.gpr.get .rdi = widen op.fd ∧
  u.gpr.get .rsi = p ∧ u.gpr.get .rdx = Bits.ofNat 64 op.requested

theorem Issue.cycle (issue : Issue X op p next x) : ToKernel X x next (RequestAt op p) := by
  refine KernelEntry.cycle issue.fetch _ fun u keep => ?_
  exact ⟨(keep _ (by decide) (by decide)).trans issue.number,
    (keep _ (by decide) (by decide)).trans issue.fd,
    (keep _ (by decide) (by decide)).trans issue.ptr,
    (keep _ (by decide) (by decide)).trans issue.amount⟩

def ExitAt (status : Bits 32) (u : Regs) :=
  u.gpr.get .rax = 60 ∧ u.gpr.get .rdi = status.setWidth 64

theorem Exits.cycle (exit : Exits X status x.a x.v) :
    ToKernel X x (pc base 0x137) (ExitAt status) := by
  refine KernelEntry.cycle exit.1 _ fun u keep => ?_
  exact ⟨(keep _ (by decide) (by decide)).trans exit.2.1,
    (keep _ (by decide) (by decide)).trans exit.2.2⟩

#print axioms KernelEntry.cycle
#print axioms Issue.cycle
#print axioms Exits.cycle

end LeanExe.X86.StaticSum
