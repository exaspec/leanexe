module

public import DirectX86.GuestMachine
public import X86Demo.ProofInfra.Proofs.Program

@[expose] public section

namespace LeanExe.X86.Execution
open _root_.X86 _root_.X86.User _root_.X86.Demo Dispatch Slot

open _root_.X86.User.WpEnv

def viewAfter (x : Machine) (r : Regs) (y : InstrState) : Machine :=
  ⟨intRegs r.user,{x.v with mem := y.mem},simd r.user⟩

def Cycle (X : Setting) (x : Machine) (post : Regs → Regs → InstrState → Prop) : Prop :=
  ∀ onFault j r,
    let s : WpEnv := ⟨X.config,x.v.kernel.space,X.footprint,onFault,⟨X.config.cfg.cpu j,r⟩⟩
    Ordinary X.config r → agrees x.a x.f r.user → s.Restarts ⟨r,x.v.mem,false⟩ →
    s.Wp ((cycleWithin (fun _ _ _ => true)).run s.env.cpu r) ⟨r,x.v.mem,false⟩ (post r)

def UserCycle (X : Setting) (x : Machine) (post : Machine → Prop) : Prop :=
  Cycle X x fun r u y =>
    y.saved = r ∧ Ordinary X.config u ∧ PrivilegedUnchanged r u ∧
      u.systemFlags.rf = false ∧ post (viewAfter x u y)

variable {X : Setting} {x : Machine} {p q : Machine → Prop}

theorem Instruction.cycle (step : Instruction X x p) : UserCycle X x p := by
  obtain ⟨bs,i,next,fetch,exec⟩ := step
  intro onFault j r s o same restart
  obtain ⟨a,f,v⟩ := x
  obtain ⟨regs,vec⟩ := same
  dsimp only at regs vec
  subst a v
  cases fetch.next
  refine WpEnv.Wp.cycle (s := s) (fetch.inSubset _ o rfl) rfl o rfl fetch.low fetch.code
    (fetch.decodes j) restart ?_
  refine (exec _ _ r o ⟨rfl,rfl⟩ restart _ (o.fetched _) ⟨rfl,rfl⟩).mono ?_
  rintro _ _ y ⟨saved,b,g,rfl,post⟩
  exact ⟨o.user.noStep,saved,⟨{o.user with},o.system,o.hidden⟩,
    ⟨rfl,⟨o.hidden,.same _⟩,⟨rfl,rfl,o.user.data⟩,⟨rfl,rfl,rfl⟩,fun _ => ⟨rfl,rfl⟩⟩,rfl,post⟩

theorem UserCycle.mono (step : UserCycle X x p) (k : ∀ y, p y → q y) : UserCycle X x q := by
  intro onFault j r s o same restart
  refine (step onFault j r o same restart).mono ?_
  rintro u y ⟨saved,ord,unchanged,rf,got⟩
  exact ⟨saved,ord,unchanged,rf,k _ got⟩

#print axioms Instruction.cycle
#print axioms UserCycle.mono

end LeanExe.X86.Execution
