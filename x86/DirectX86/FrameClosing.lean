module

public import DirectX86.FrameOpening

@[expose] public section

namespace LeanExe.X86.Execution
open _root_.X86 _root_.X86.User _root_.X86.Demo Dispatch Slot

open Native FrameContract FrameEntry

variable {α : Type} {m : Wasm.Module} {im : Native.Image} {X : Setting} {s : Site}
  {h : Host α} {st t : Wasm.Store α} {i j n off stop size idx : Nat}
  {v w u : MachineView} {a b : IntRegs} {x y : Machine} {P : Nat → Prop}
  {ws us : Words} {args vs : List Wasm.Value} {fn : Wasm.Function}
  {debit p q : Nat} {F : Allocation m im X s h x size debit stop}

theorem Backing.restore (r : Backing F v) :
    Cells X (s.code+(stop-21)) ((chunk im (stop-21) 21).map UInt8.toBitVec)
      F.layout.sp 3 (saved x.a F.caller) v := by
  have := F.placed.before_stack
  have := F.placed.call
  have := F.placed.top
  have := F.layout.bottom
  have := F.layout.base
  have := F.layout.top
  have := F.upper
  have := F.lower
  refine ⟨r.apart,?_,by omega,by omega,r.code.slice _ _,?_⟩
  · rw [chunk_length _ _ _ (by omega)]
    omega
  · intro i lt
    have eq : (addr F.layout.sp i).toNat = F.layout.sp.toNat + 8*i := by
      have ht : BitVec.toNat F.layout.sp + 24 = s.stackTop := F.layout.top
      simp [addr, disp, Bits.ofNat, Bits.toNat, BitVec.toNat_add]
      omega
    rw [eq]
    exact r.saves i lt

theorem Resident.funds (r : Resident F st ws y) :
    Budget.Field X y.v F.layout.field F.balance := by
  have := F.placed.instance_low
  have := F.placed.instance_align
  have := F.layout.address
  refine ⟨by omega,by omega,?_,?_⟩
  · rw [F.layout.address]; exact r.data.funds _ (.inl rfl)
  · rw [F.layout.address]; exact r.data.funds _ (.inr rfl)

theorem InFrame.refunded {status : UInt32} (r : InFrame F st ws (stop-21) y)
    (result : (y.a.gpr.get .rax).setWidth 32 = status.toBitVec)
    (out : VectorAt X y.v s.vector vs) (fit : vs.length ≤ s.count) :
    Reaches X (fun b w => Returned m im X s h x st status vs ⟨b,w,y.f⟩ ∧
      Writes X s.debit.contains y.v w) 5 y.a y.v := by
  obtain ⟨_,_,_,_,frame⟩ := F.proof
  have before := F.placed.before_instance
  have := F.layout.address
  have := F.upper
  have := F.lower
  have ready := frame.finish (a := y.a) (balance := s.budget) F.policy
    (F.layout.rsp F.placed F.rsp) (by decide : 3 ≤ 3)
    (by rw [F.target]; exact F.placed.returnOK)
    (by simpa only [pc,Nat.add_zero] using r.2)
    (r.1.rsp.trans F.layout.alloc.symm)
    (by rw [r.1.instanceReg]; exact F.layout.pointer) (by omega)
    (F.layout.separate F.placed) r.1.backing.restore r.1.funds
  refine ready.mono ?_
  rintro b w ⟨rfl,money,rip,df,regs⟩
  have refund := Writes.refund (f := F.layout) (X := X) r.1.backing.apart
  have changed : Writes X s.localByte y.v _ := refund.weaken fun _ e => .inr e
  have owned : Writes X (s.owned m) y.v _ := changed.weaken fun _ e => Site.owns_local e
  refine ⟨?_,refund⟩
  refine ⟨rip.trans F.target,?_,?_,r.1.retained.restore regs,?_,?_,df.trans r.1.df,r.1.fp,
    changed.arguments F.placed out fit,?_,?_,owned.preserves F.stable F.clean r.1.world,
    r.1.backing.apart,owned.installed F.placed r.1.backing.code,?_,
    Kept.trans r.1.backing.caller owned.kept⟩
  · have top : BitVec.toNat (x.a.gpr.get .rsp) + 8 = s.stackTop := F.rsp
    have := F.placed.top
    simp [regs,returned,Table.get_set,BitVec.toNat_add]
    omega
  · simp [regs,returned,Table.get_set,result]
  · simp [regs,returned,Table.get_set]
  · simp [regs,returned,Table.get_set]
  · intro j hi
    obtain ⟨_,old⟩ := r.1.backing.vector j hi
    exact old.refresh refund.kernel
  · exact r.1.data.transfer F.placed (changed.weaken fun _ e => .inl e)
      (Budget.Field.fundsAt money F.layout.address)
  · intro j hi
    obtain ⟨_,old⟩ := r.1.backing.stack j hi
    exact old.refresh refund.kernel

theorem InFrame.close {status : UInt32} (r : InFrame F st ws (stop-21) y)
    (result : (y.a.gpr.get .rax).setWidth 32 = status.toBitVec)
    (out : VectorAt X y.v s.vector vs) (fit : vs.length ≤ s.count) :
    Reaches X (fun b w => Returned m im X s h x st status vs ⟨b,w,y.f⟩) 5 y.a y.v := by
  exact (r.refunded result out fit).mono fun _ _ hit => hit.1

#print axioms InFrame.refunded
#print axioms InFrame.close

end LeanExe.X86.Execution
