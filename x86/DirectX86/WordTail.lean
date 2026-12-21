module

public import DirectX86.WordStep

@[expose] public section

namespace LeanExe.X86.Execution.Bulk
open _root_.X86 X86.User X86.Insn X86.User.WpEnv X86.Demo Dispatch Slot Native Native.Interval

set_option maxRecDepth 12000

variable {X : Setting} {im : Native.Image} {base p i j n len m k : Nat}
    {ws arr : Words} {src dst : U64} {a b : IntRegs} {v w : MachineView}
    {x : UInt64}

theorem Iteration.writeStep (step : Iteration im p k)
    (data : Cells X base (text im) dst m ws v)
    (rip : a.rip = pc base (p+k)) (ptr : a.gpr.get .rdi = addr dst j)
    (val : a.gpr.get .rax = x.toBitVec) (lt : j < m) :
    Reaches X (fun b w => b.rip = pc base (p+k+7) ∧ b.flags.df = a.flags.df ∧
      b.gpr = a.gpr.set .rdi (addr dst (j+1)) ∧
      Cells X base (text im) dst m (put ws j x) w ∧ Outside X dst m v w) 2 a v := by
  obtain ⟨al,lo⟩ := data.limits lt
  refine Slot.step data.text data.low step.store rip fun _ _ _ plain restart =>
    write plain restart ptr al lo (data.data j lt _ (.inr rfl)) rfl ?_
  have atNew := data.update lt x
  have unchanged := data.outside lt x
  dsimp only
  rw [val]
  refine Slot.step atNew.text atNew.low step.bumpDst rfl fun _ _ _ _ _ =>
    bump .rdi _ _ _ _ fun _ df => ?_
  rw [Reaches]
  refine ⟨rfl,df,?_,atNew,unchanged⟩
  simp [IntRegs.set,ptr,next]

theorem Iteration.branch (step : Iteration im p k)
    (data : Cells X base (text im) dst m ws v)
    (rip : a.rip = pc base (p+k+7))
    (cx : a.gpr.get .rcx = BitVec.ofNat 64 (n+1)) (small : n+1 < 2^32) :
    Reaches X (fun b w => b.rip = pc base (if n = 0 then p+k+11 else p) ∧
      w = v ∧ b.flags.df = a.flags.df ∧ b.gpr = a.gpr.set .rcx (BitVec.ofNat 64 n))
      2 a v := by
  have low : (pc base (p+k+11) + -BitVec.ofNat 64 (k+11)).toNat < 2^47 := by
    rw [back]
    have := data.low
    have len := (Bool.and_eq_true_iff.mp step.store).1
    simp only [decide_eq_true_eq] at len
    exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) (by omega)
  refine Slot.step data.text data.low step.dec rip fun _ _ _ _ _ =>
    count small cx fun f z df => ?_
  refine Slot.step data.text data.low step.jnz rfl fun _ _ _ _ _ =>
    .jcc low (fun yes => ?_) fun no => ?_
  · change (!f.zf) = true at yes
    have ne : n ≠ 0 := fun eq => by simp [z.mpr eq] at yes
    rw [Reaches,ite_eq_right ne]
    exact ⟨back base p k,rfl,df,rfl⟩
  · change (!f.zf) = false at no
    rw [Reaches,ite_eq_left (z.mp (by simpa using no))]
    exact ⟨rfl,rfl,df,rfl⟩

theorem Iteration.finish (step : Iteration im p k)
    (data : Cells X base (text im) dst m ws v)
    (rip : a.rip = pc base (p+k)) (ptr : a.gpr.get .rdi = addr dst j)
    (val : a.gpr.get .rax = x.toBitVec) (lt : j < m)
    (cx : a.gpr.get .rcx = BitVec.ofNat 64 (n+1)) (small : n+1 < 2^32) :
    Reaches X (fun b w => b.rip = pc base (if n = 0 then p+k+11 else p) ∧
      b.flags.df = a.flags.df ∧ b.gpr = (a.gpr.set .rdi (addr dst (j+1))).set .rcx
        (BitVec.ofNat 64 n) ∧ Cells X base (text im) dst m (put ws j x) w ∧ Outside X dst m v w)
      4 a v := by
  refine (step.writeStep data rip ptr val lt).bind ?_
  rintro b w ⟨here,df,regs,wrote,out⟩
  refine (step.branch wrote here (n := n) (by simp [regs,Table.get_set,cx]) small).mono ?_
  rintro c u ⟨last,rfl,dc,endAt⟩
  exact ⟨last,dc.trans df,by rw [endAt,regs],wrote,out⟩

#print axioms Iteration.writeStep
#print axioms Iteration.branch
#print axioms Iteration.finish

end LeanExe.X86.Execution.Bulk
