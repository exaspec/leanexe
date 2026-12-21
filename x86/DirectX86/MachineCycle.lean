module

public import DirectX86.GuestMachine
public import X86Demo.ProofInfra.Proofs.Program

@[expose] public section

namespace LeanExe.X86.Execution
open _root_.X86 _root_.X86.User _root_.X86.Demo Dispatch Slot

open _root_.X86.User.WpEnv

def Cycle (X : Setting) (x : Machine) (post : Regs → Regs → InstrState → Prop) : Prop :=
  ∀ onFault j r,
    let s : WpEnv := ⟨X.config,x.v.kernel.space,X.footprint,onFault,⟨X.config.cfg.cpu j,r⟩⟩
    Ordinary X.config r → agrees x.a x.f r.user → s.Restarts ⟨r,x.v.mem,false⟩ →
    s.Wp ((cycleWithin (fun _ _ _ => true)).run s.env.cpu r) ⟨r,x.v.mem,false⟩ (post r)

def MappedFault (X : Setting) (x : Machine) (ready post : Machine → Prop) (r : Regs)
    (e : Exception) (y : InstrState) :=
  y.delayed = true ∧ Resumes X x ready post r y ∧
    ∃ la acc cause, e = .pageFault la acc cause ∧ (x.v.kernel.space.lookup acc.kind la.toNat).isSome

def UserCycle (X : Setting) (x : Machine) (post : Machine → Prop) : Prop :=
  ∃ ready, ready x ∧ ∀ z, ready z → ∀ j r, Ordinary X.config r → agrees z.a z.f r.user →
    User.Wp X.config z.v.kernel.space X.footprint (After X z ready post r)
      (MappedFault X z ready post r)
      ((cycleWithin (fun _ _ _ => true)).run (X.config.cfg.cpu j) r) ⟨r,z.v.mem,false⟩

variable {X : Setting} {x : Machine} {p q : Machine → Prop}

theorem Instruction.cycle (step : Instruction X x p) : UserCycle X x p := by
  obtain ⟨ready,initial,run⟩ := step
  refine ⟨ready,initial,?_⟩
  intro z hz j r o same
  obtain ⟨bs,i,next,fetch,exec⟩ := run z hz
  let fault := MappedFault X z ready p r
  let s : WpEnv := ⟨X.config,z.v.kernel.space,X.footprint,fault,⟨X.config.cfg.cpu j,r⟩⟩
  have restart : s.Restarts ⟨r,z.v.mem,false⟩ := by
    refine fun _ _ _ hit => ⟨rfl,.inl ⟨rfl,?_⟩,_,_,_,rfl,hit⟩
    simpa only [viewAfter,same.1,same.2] using hz
  have resume : Restorable s X z ready p r := fun y h _ _ _ hit => ⟨rfl,h,_,_,_,rfl,hit⟩
  obtain ⟨a,v,f⟩ := z
  obtain ⟨regs,vec⟩ := same
  dsimp only at regs vec
  subst a f
  refine WpEnv.Wp.cycle (s := s) (fetch.inSubset _ o rfl) rfl o rfl fetch.low fetch.code
    (fetch.decodes j) restart ?_
  exact (exec _ _ r o ⟨rfl,rfl⟩ restart resume).mono fun _ _ _ h => ⟨h.2.1.user.noStep,h⟩

theorem weaken_wp {α : Type} {t : Prog α} {h space f} {y : InstrState}
    {P Q : α → InstrState → Prop} {F G : Exception → InstrState → Prop}
    (w : User.Wp h space f P F t y) (ok : ∀ a z, P a z → Q a z)
    (fault : ∀ e z, F e z → G e z) : User.Wp h space f Q G t y := by
  induction t generalizing y with
  | ret => exact ok _ _ w
  | exit e => cases e <;> first | exact w | exact fault _ _ w
  | ask _ _ ih => exact ⟨w.1,w.2.mono fun a _ => ih a⟩

theorem UserCycle.mono (step : UserCycle X x p) (k : ∀ y, p y → q y) : UserCycle X x q := by
  obtain ⟨ready,initial,run⟩ := step
  exact ⟨ready,initial,fun z hz j r o same => weaken_wp (run z hz j r o same)
    (fun _ _ h => h.mono k) (fun _ _ h => ⟨h.1,h.2.1.mono k,h.2.2⟩)⟩

#print axioms Instruction.cycle
#print axioms UserCycle.mono

end LeanExe.X86.Execution
