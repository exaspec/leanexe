module

public import DirectX86.Allocation

@[expose] public section

namespace LeanExe.X86.Execution
open _root_.X86 _root_.X86.User _root_.X86.Demo Dispatch Slot

open Native FrameContract FrameEntry

variable {α : Type} {m : Wasm.Module} {im : Native.Image} {X : Setting} {s : Site}
  {h : Host α} {st t : Wasm.Store α} {i j n off stop size idx : Nat}
  {v w u : MachineView} {a b : IntRegs} {x y : Machine} {P : Nat → Prop}
  {ws us : Words} {args vs : List Wasm.Value} {fn : Wasm.Function}
  {debit p q : Nat} {F : Allocation m im X s h x size debit stop}

theorem StackMap.scratch_safe (l : StackMap s size) : clear l.scratch.contains l.saves := by
  have := l.base
  intro i hit claim
  simp only [StackMap.saves,StackMap.scratch,Region.contains] at hit claim
  omega

theorem StackMap.scratch_writes (l : StackMap s size) (step : Outside X l.bp (size/8) v w) :
    Writes X l.scratch.contains v w := by
  refine Writes.of_outside step ?_
  intro i lo hi
  exact ⟨lo,by dsimp [scratch]; omega⟩

theorem Resident.scratch {z : Machine} (r : Resident F st ws y)
    (step : Outside X F.layout.bp (size/8) y.v z.v)
    (cells : Cells X s.code (Interval.text im) F.layout.bp (size/8) us z.v)
    (sp : z.a.gpr.get .rsp = F.layout.bp)
    (inst : z.a.gpr.get .r12 = y.a.gpr.get .r12)
    (vec : z.a.gpr.get .r13 = y.a.gpr.get .r13)
    (keep : Retains y.a z.a) (df : z.a.flags.df = y.a.flags.df)
    (fp : z.f.standard) : Resident F st us z := by
  have writes := F.layout.scratch_writes step
  have inside : ∀ i, F.layout.scratch.contains i → s.owned m i :=
    fun _ e => Site.owns_local (.inl (F.layout.inner e))
  exact ⟨r.backing.change writes inside F.layout.scratch_safe,
    r.data.stable F.placed writes (fun _ e => .inl (F.layout.inner e)),
    (writes.weaken inside).preserves F.stable F.clean r.world, r.admits,cells,sp,
    inst.trans r.instanceReg,vec.trans r.vectorReg,r.retained.trans keep,df.trans r.df,fp⟩

theorem InFrame.travel (r : InFrame F st ws p y) (run : Interval.Travel im (size/8) p q ws us n) :
    Reaches X (fun b w => InFrame F st us q ⟨b,w,y.f⟩) n y.a y.v := by
  refine (run r.slots).mono ?_
  rintro b w ⟨⟨rip,sp,cells⟩,keep,df,step⟩
  exact ⟨r.1.scratch step cells sp (keep _ (by decide) (by decide))
    (keep _ (by decide) (by decide)) keep.retains df r.1.fp,rip⟩

#print axioms InFrame.travel

end LeanExe.X86.Execution
