module

public import DirectX86.StreamReply
public import X86Demo.ProofInfra.Proofs.Adequate

@[expose] public section

open X86 X86.User X86.User.Linux
namespace LeanExe.X86.StaticSum.Kernel

set_option maxRecDepth 12000

open X86.Demo Execution

variable {X : Setting} {sys : System} {observe : Log → Prop} {status : Bits 32}
    {x : Machine} {u : UserRegs} {v : View interface State} {r : Regs}

structure Place where
  accepts : Machine → Prop
  resume : Bool

def atMachine (x : Machine) : Place := ⟨(· = x), false⟩

def observed (u : UserRegs) (v : View interface State) : Machine :=
  ⟨intRegs u,v,simd u⟩

structure Holds (c : Place) (u : UserRegs) (v : View interface State) : Prop where
  plain : Plain u
  ready : Ready v.kernel 0
  state : c.accepts (observed u v)
  resumed : c.resume = true → u.systemFlags.rf = true

variable {t : Place}

theorem Holds.again (h : Holds t u v) {P : UserRegs → View interface State → Prop}
    (same : ∀ u v, Holds t u v → P u v) : Linux.Resumed P u v := by
  intro junk
  refine same _ _ ⟨{h.plain with},h.ready,h.state,?_⟩
  intro on
  exact Bool.or_eq_true_iff.mpr (.inl (h.resumed on))

def Retires (X : Setting) (sys : System) (observe : Log → Prop) (status : Bits 32)
    (c : Place) (children : Place → Prop) : Prop :=
  ∀ {σ : Type} (p : Spec interface State σ) a,
    (∀ u v, Holds c u v → p.Inv a u v) →
    (∀ d, children d → ∀ u v, Holds d u v → p.After a false u v) →
    ∀ r v j, Holds c r.user v → Ordinary X.config r →
      Wp X.config v.kernel.space X.footprint
        (p.Done X.footprint X.scope.linux (streams sys) (outcome observe status) 0 a v)
        (p.Raised X.footprint X.scope.linux (streams sys) (outcome observe status) 0 a v)
        ((cycleWithin (fun _ _ _ => true)).run (X.config.cfg.cpu j) r) ⟨r,v.mem,false⟩

inductive Plan (X : Setting) (sys : System) (observe : Log → Prop) (status : Bits 32) :
    Place → Type where
  | step {t children} (now : Retires X sys observe status t children)
      (next : ∀ d, children d → Plan X sys observe status d) : Plan X sys observe status t

def Finishes (X : Setting) (sys : System) (observe : Log → Prop) (status : Bits 32) (t : Place) :=
  Nonempty (Plan X sys observe status t)

theorem Finishes.of_step {children : Place → Prop}
    (now : Retires X sys observe status t children)
    (next : ∀ d, children d → Finishes X sys observe status d) :
    Finishes X sys observe status t :=
  ⟨.step now fun d h => Classical.choice (next d h)⟩

theorem Finishes.build
    (now : Retires X sys observe status t (Finishes X sys observe status)) :
    Finishes X sys observe status t :=
  .of_step now fun _ => id

def tree (X : Setting) (sys : System) (observe : Log → Prop) (status : Bits 32) :
    Spec interface State (Σ t, Plan X sys observe status t) where
  Inv a := Holds a.1
  Next
    | ⟨_,.step _ next⟩, b => ∃ d h, b = ⟨d,next d h⟩

theorem Plan.ends (path : Plan X sys observe status t) :
    (tree X sys observe status).Ends ⟨t,path⟩ := by
  induction path with
  | step _ _ ih => exact .step fun _ ⟨_,_,eq⟩ => eq ▸ ih ..

theorem refines (valid : X.footprint.Valid) :
    Refines (isaWithin fun _ _ _ => true) X.config X.footprint X.scope.linux
      (streams sys) (outcome observe status) 0 (tree X sys observe status) where
  valid := valid
  quiet := passive
  answers := answerExists
  calm _ _ _ h := h.ready.calm
  current _ _ _ h := switchTo_alone h.ready.stores.2
  interrupt _ _ _ h :=
    paging_wp rfl (interrupt_wp h.ready.toPlain (h.again fun _ _ same => .inr ⟨rfl,same⟩))
  instruction := by
    rintro ⟨_,now,next⟩ r v j h mode hidden
    rw [isaWithin_plain mode.1.runsPlainly]
    refine now (tree X sys observe status) _ (fun _ _ => id) ?_ _ _ _ h ⟨h.plain,mode.1,hidden⟩
    exact fun d q _ _ there => .inl ⟨⟨d,next d q⟩,⟨d,q,rfl⟩,there⟩

def Starts (X : Setting) (sys : System) (observe : Log → Prop) (status : Bits 32)
    (x : Machine) : Prop :=
  ∃ P : Machine → Prop, P x ∧ Finishes X sys observe status ⟨P,false⟩

theorem Starts.total {s : UserMachine interface State}
    (halts : Starts X sys observe status (observed u s.view))
    (valid : X.footprint.Valid) (alone : Alone X.footprint ⟨s, ([] : Log),[]⟩ 0 s.view)
    (start : s.threads.get 0 = .ready u) (plain : Plain u) (ready : Ready s.kernel 0) :
    Total x86Isa X.config X.scope.linux (streams sys) ⟨s,[],[]⟩
      fun _ => (outcome observe status).post := by
  obtain ⟨P,here,⟨path⟩⟩ := halts
  exact (adequate _ _ _ _ (isaWithin fun _ _ _ => true) X.config X.footprint X.scope.linux
    (streams sys) (outcome observe status) (tree X sys observe status) _ 0 ⟨_,path⟩ u s.view
    (refines valid) alone start ⟨plain,ready,here,nofun⟩ trivial ⟨0,_,rfl,.start⟩).2.2 id path.ends

#print axioms refines
#print axioms Starts.total

end LeanExe.X86.StaticSum.Kernel
