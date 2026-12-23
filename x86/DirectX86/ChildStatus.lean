module

public import DirectX86.ChildStart
public import DirectX86.FrameClosing

@[expose] public section

namespace LeanExe.X86.Execution
open _root_.X86 _root_.X86.User _root_.X86.Demo Dispatch Slot

open Native FrameContract FrameEntry

variable {α : Type} {m : Wasm.Module} {im : Native.Image} {X : Setting} {s : Site}
  {h : Host α} {st t : Wasm.Store α} {i j n off stop size idx : Nat}
  {v w u : MachineView} {a b : IntRegs} {x y : Machine} {P : Nat → Prop}
  {ws us : Words} {args vs : List Wasm.Value} {fn : Wasm.Function}
  {debit p q : Nat} {F : Allocation m im X s h x size debit stop}

variable {first count next : Nat} {r d : Region} {z : Machine}
  {status : UInt32}

variable {exit target : Nat}

theorem InFrame.testStatus (r : InFrame F st ws (p+16) y)
    (ops : Interval.CallBytes im p first target exit)
    (result : (y.a.gpr.get .rax).setWidth 32 = status.toBitVec) :
    Reaches X (fun b w => InFrame F st ws (if status = 0 then p+24 else exit) ⟨b,w,y.f⟩ ∧
      (b.gpr.get .rax).setWidth 32 = status.toBitVec) 2 y.a y.v := by
  refine (ops.status r.2 r.1.cells.low r.1.cells.text result).mono ?_
  rintro b w ⟨rip,regs,df,rfl⟩
  refine ⟨⟨⟨r.1.backing,r.1.data,r.1.world,r.1.admits,r.1.cells,?_,?_,?_,?_,
    df.trans r.1.df,r.1.fp⟩,rip⟩,?_⟩
  · exact regs.symm ▸ r.1.rsp
  · exact regs.symm ▸ r.1.instanceReg
  · exact regs.symm ▸ r.1.vectorReg
  · intro g prot
    simp only [regs,r.1.retained g prot]
  · rwa [regs]

theorem Paused.failed (r : Paused F first count ws y)
    (ops : Interval.CallBytes im p first target (stop-21))
    (back : Returned m im X (F.child first count (p+16)) h y t status vs z)
    (ok : h.admits t.host) (bad : status ≠ 0) :
    Reaches X (fun b w => Returned m im X s h x t status [] ⟨b,w,z.f⟩) 7 z.a z.v := by
  obtain ⟨us,atPC,_⟩ := r.resume back ok
  refine (atPC.testStatus ops back.status).bind (k := 5) ?_
  rintro b w ⟨exit,result⟩
  rw [ite_eq_right bad] at exit
  refine exit.close result ?_ (Nat.zero_le _)
  have bound : s.vector.toNat + 8*s.count < 2^47 :=
    F.placed.low s.args (.tail _ (.tail _ List.mem_cons_self))
  simp [VectorAt]
  omega

theorem Paused.success (r : Paused F first count ws y)
    (ops : Interval.CallBytes im p first target exit)
    (back : Returned m im X (F.child first count (p+16)) h y t 0 vs z)
    (ok : h.admits t.host) (fit : vs.length ≤ count) :
    ∃ us, (∀ i, i < first → us i = ws i) ∧ AtWords us first vs ∧
    Reaches X (fun b w => InFrame F t us (p+24) ⟨b,w,z.f⟩) 2 z.a z.v := by
  obtain ⟨us,pcAt,same⟩ := r.resume back ok
  refine ⟨us,same,r.window.read pcAt.1.cells back.results fit,?_⟩
  exact (pcAt.testStatus ops back.status).mono fun _ _ after => after.1

#print axioms Paused.failed
#print axioms Paused.success

end LeanExe.X86.Execution
