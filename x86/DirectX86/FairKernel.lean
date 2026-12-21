module

public import DirectX86.FairCycle

@[expose] public section

open X86 X86.User X86.User.Linux
namespace LeanExe.X86.StaticSum.Kernel

set_option maxRecDepth 12000

open X86.Demo Execution

variable {X : Setting} {sys : System} {output : List Byte} {status : Bits 32}
    {x : Machine} {u : UserRegs} {v : View interface State} {r : Regs}

def ContinuesAt (X : Setting) (sys : System) (output : List Byte) (status : Bits 32)
    (Q : UserRegs → View interface State → Prop) : Prop :=
  ∀ u v, Plain u → Ready v.kernel 0 → Starts X sys output status (observed u v) → Q u v

theorem Starts.kernel {args : Regs → Prop} {ip : U64}
    (call : ToKernel X x ip args)
    (reply : ∀ Q, ContinuesAt X sys output status Q →
      ∀ r z r11, Ready x.v.kernel 0 → args z → Plain (syscallContext r z) →
      agrees { (x.a.set .rcx ip).set .r11 r11 with rip := ip } x.f (syscallContext r z) →
      KernelProgWp X.footprint X.scope.linux (streams sys) (outcome output status) 0 Q
        (syscall .any X.scope 0 (syscallContext r z)) [] x.v) :
    Starts X sys output status x := by
  refine ⟨(· = x),rfl,Finishes.build ?_⟩
  intro σ p a same next r v j h o
  have eq : observed r.user v = x := h.state
  subst x
  let faults := p.Raised X.footprint X.scope.linux (streams sys) (outcome output status) 0 a v
  let s : WpEnv := ⟨X.config,v.kernel.space,X.footprint,faults,X.config.cfg.cpu j,r⟩
  have restart : s.Restarts ⟨r,v.mem,false⟩ := fun _ _ _ ok =>
    paging_wp rfl (pageFault_wp h.ready.toPlain (Option.some_get ok).symm
      (h.again fun _ _ kept => .inr ⟨rfl,same _ _ kept⟩))
  refine weaken_wp (call faults j r o ⟨rfl,rfl⟩ restart) ?_ (fun _ _ => id)
  rintro z y ⟨saved,mem,entry,_,arg,plain,r11,regs⟩
  have system : z.inUserMode = false := by
    change (z.system.cpl == ring3) = false
    rw [entry.system]
    rfl
  change y.mem = v.mem at mem
  rw [Spec.Done,saved,mem,system]
  exact ⟨entry,paging_wp rfl (reply _ (fun _ _ plain ok fin => fin.advance next plain ok)
    _ _ _ h.ready arg plain regs)⟩

theorem Starts.exit (bytes : Linux.output 1 x.v.trace = output)
    (call : ToKernel X x (Dispatch.pc base 0x137) (ExitAt status)) :
    Starts X sys output status x := by
  refine Starts.kernel call ?_
  rintro Q _ r z _ p ⟨number,code⟩ _ _
  refine exit_wp (u := syscallContext r z) p number ?_
  refine ⟨bytes,?_⟩
  change ExitStatus.exited ((z.gpr.get .rdi).slice 0 8) = _
  rw [code]
  rfl

#print axioms Starts.kernel
#print axioms Starts.exit
end LeanExe.X86.StaticSum.Kernel
