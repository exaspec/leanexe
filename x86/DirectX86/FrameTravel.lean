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

theorem Resident.local {z : Machine} {low : U64} {count : Nat} (r : Resident F st ws y)
    (step : Outside X low count y.v z.v)
    (bottom : s.stackLow ≤ low.toNat) (top : low.toNat + 8*count ≤ F.layout.sp.toNat)
    (cells : Cells X s.code (Interval.text im) F.layout.bp (size/8) us z.v)
    (sp : z.a.gpr.get .rsp = F.layout.bp)
    (inst : z.a.gpr.get .r12 = y.a.gpr.get .r12)
    (vec : z.a.gpr.get .r13 = y.a.gpr.get .r13)
    (keep : Retains y.a z.a) (df : z.a.flags.df = y.a.flags.df)
    (fp : z.f.standard) : Resident F st us z := by
  let region : Region := ⟨low.toNat,8*count⟩
  have writes : Writes X region.contains y.v z.v :=
    Writes.of_outside step fun _ lo hi => ⟨lo,hi⟩
  have stack : ∀ i, region.contains i → s.stack.contains i := by
    have := F.layout.top
    intro i hit
    simp only [region,Region.contains,Site.stack] at *
    omega
  have inside : ∀ i, region.contains i → s.owned m i :=
    fun _ hit => Site.owns_local (.inl (stack _ hit))
  have clear : Execution.clear region.contains F.layout.saves := by
    intro i hit claim
    simp only [StackMap.saves,region,Region.contains] at hit claim
    omega
  exact ⟨r.backing.change writes inside clear,
    r.data.stable F.placed writes (fun _ hit => .inl (stack _ hit)),
    (writes.weaken inside).preserves F.stable F.clean r.world, r.admits,cells,sp,
    inst.trans r.instanceReg,vec.trans r.vectorReg,r.retained.trans keep,df.trans r.df,fp⟩

theorem Resident.scratch {z : Machine} (r : Resident F st ws y)
    (step : Outside X F.layout.bp (size/8) y.v z.v)
    (cells : Cells X s.code (Interval.text im) F.layout.bp (size/8) us z.v)
    (sp : z.a.gpr.get .rsp = F.layout.bp)
    (inst : z.a.gpr.get .r12 = y.a.gpr.get .r12)
    (vec : z.a.gpr.get .r13 = y.a.gpr.get .r13)
    (keep : Retains y.a z.a) (df : z.a.flags.df = y.a.flags.df)
    (fp : z.f.standard) : Resident F st us z := by
  exact r.local step F.layout.bottom (by have := F.layout.base; omega) cells sp inst vec keep df fp

theorem InFrame.travel (r : InFrame F st ws p y) (run : Interval.Travel im (size/8) p q ws us n) :
    Reaches X (fun b w => InFrame F st us q ⟨b,w,y.f⟩) n y.a y.v := by
  refine (run r.slots).mono ?_
  rintro b w ⟨⟨rip,sp,cells⟩,keep,df,step⟩
  exact ⟨r.1.scratch step cells sp (keep _ (by decide) (by decide))
    (keep _ (by decide) (by decide)) keep.retains df r.1.fp,rip⟩

#print axioms Resident.local
#print axioms InFrame.travel

end LeanExe.X86.Execution
