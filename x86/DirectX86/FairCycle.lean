module

public import DirectX86.FairPlan

@[expose] public section

open X86 X86.User X86.User.Linux
namespace LeanExe.X86.StaticSum.Kernel

set_option maxRecDepth 12000

open X86.Demo Execution

variable {X : Setting} {sys : System} {observe : Log → Prop} {status : Bits 32}
    {x : Machine} {u : UserRegs} {v : View interface State} {r : Regs}
variable {σ : Type} {p : Spec interface State σ} {a : σ} {b : Bool} {ready post : Machine → Prop}

theorem later (h : p.After a false u v) : p.After a b u v :=
  .inl (h.resolve_right fun e => Bool.noConfusion e.1)

theorem Starts.advance (h : Starts X sys observe status (observed u v))
    (next : ∀ d, Finishes X sys observe status d → ∀ u v, Holds d u v → p.After a false u v)
    (plain : Plain u) (ok : Ready v.kernel 0) : p.After a b u v := by
  obtain ⟨_,here,path⟩ := h
  exact later (next _ path _ _ ⟨plain,ok,here,nofun⟩)

theorem Starts.compute (run : UserCycle X x post)
    (rest : ∀ y, post y → Starts X sys observe status y) :
    Starts X sys observe status x := by
  obtain ⟨I,now,cycle⟩ := run
  have step (rf : Bool)
      (progress : rf = false → Finishes X sys observe status ⟨I,true⟩) :
      Finishes X sys observe status ⟨I,rf⟩ := by
    apply Finishes.build
    intro σ p a same next r v j h o
    have inspect := cycle (observed r.user v) h.state j r o ⟨rfl,rfl⟩
    refine weaken_wp inspect ?_ ?_
    · rintro u y ⟨_,ou,kept,endAt⟩
      rw [Spec.Done,ou.inUser]
      refine ⟨kept,?_⟩
      change p.After a false u.user {v with mem := y.mem}
      rcases endAt with ⟨_,done⟩ | ⟨⟨off,eq⟩,again⟩
      · exact (rest _ done).advance next ou.user h.ready
      · have unset : rf = false :=
          Bool.eq_false_iff.mpr fun on => Bool.noConfusion (off.symm.trans (h.resumed on))
        exact next _ (progress unset) _ _ ⟨ou.user,h.ready,again,fun _ => eq ▸ rfl⟩
    · rintro e y ⟨delayed,resumes,la,acc,cause,rfl,mapped⟩
      refine paging_wp rfl (pageFault_wp h.ready.toPlain (Option.some_get mapped).symm ?_)
      rcases resumes with ⟨saved,again⟩ | ⟨⟨oy,_⟩,done⟩
      · have hold : Holds ⟨I,rf⟩ y.saved.user {v with mem := y.mem} :=
          ⟨saved ▸ h.plain,h.ready,again,saved ▸ h.resumed⟩
        exact hold.again fun u w ok => .inr ⟨delayed,same u w ok⟩
      · obtain ⟨P,there,path⟩ := rest _ done
        have hold : Holds ⟨P,false⟩ y.saved.user {v with mem := y.mem} :=
          ⟨oy.user,h.ready,there,nofun⟩
        exact hold.again fun u w ok => later (next _ path u w ok)
  exact ⟨I,now,step false fun _ => step true nofun⟩

#print axioms Starts.compute
end LeanExe.X86.StaticSum.Kernel
