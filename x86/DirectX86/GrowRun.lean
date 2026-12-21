module

public import DirectX86.PageResult

@[expose] public section

namespace LeanExe.X86.Execution
open _root_.X86 _root_.X86.User _root_.X86.Demo Dispatch Slot

open Native Native.Interval

variable {α : Type} {m : Wasm.Module} {im : Native.Image} {X : Setting} {s : Site}
  {h : Host α} {st t : Wasm.Store α} {i j n off stop size idx : Nat}
  {v w u : MachineView} {a b : IntRegs} {x y : Machine} {P : Nat → Prop}
  {ws us : Words} {args vs : List Wasm.Value} {fn : Wasm.Function}

  {debit p q : Nat} {F : Allocation m im X s h x size debit stop}
  {z : Machine} {value : UInt64} {view : View} {first last : Builder}

open Sim

theorem InFrame.grow (r : InFrame F st ws first.code.size y)
    (seen : Seen view (Native.pages i true) first () last) (image : view.image = im)
    (room : view.slots ≤ size/8)
    (delta : UInt32) (input : ws i = delta.toUInt64)
    (ok : st.mem.pages + delta.toNat ≤ capacity m →
      Shape m (withPages st (st.mem.pages+delta.toNat))) :
    let count := st.mem.pages + delta.toNat
    let next := if count ≤ capacity m then withPages st count else st
    let result : UInt32 := if count ≤ capacity m then st.mem.pages.toUInt32 else 0xffffffff
    Quiet X y (InFrame F next (put ws i result.toUInt64) last.code.size) := by
  subst im
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,pos,load,test,br,error,write,skip,done,fail,join,save⟩ :=
    seen.growth
  rw [← pos] at r
  apply Quiet.after (r.getA load rfl room)
  rintro a v ⟨atTest,rax⟩
  rw [input] at rax
  apply Quiet.after (atTest.testGrowth test rfl delta rax)
  rintro b w ⟨atBranch,total,prev,above⟩
  apply Quiet.after (atBranch.jcc .above br rfl error)
  rintro d u ⟨atTarget,regs,_⟩
  dsimp only
  by_cases fits : st.mem.pages+delta.toNat ≤ capacity m
  · rw [ite_eq_left fits,ite_eq_left fits]
    rw [ite_eq_right (mt above.mp (Nat.not_lt.mpr fits))] at atTarget
    have amount : d.gpr.get .rax = Bits.ofNat 64 (st.mem.pages+delta.toNat) := by
      rw [regs,total]
    apply Quiet.after (atTarget.savePages write rfl (ok fits) amount)
    rintro _ _ ⟨atJump,rcx⟩
    apply Quiet.after (atJump.go skip rfl done)
    rintro _ _ ⟨atSave,same⟩
    apply Quiet.reaches (atSave.save (value := st.mem.pages.toUInt32.toUInt64)
      save rfl room (by rw [same,rcx,regs,prev]; exact pageBits r.1.data.toShape.pages_le))
    exact fun _ _ hit => hit
  · rw [ite_eq_right fits,ite_eq_right fits]
    rw [ite_eq_left (above.mpr (Nat.lt_of_not_ge fits))] at atTarget
    apply Quiet.after (atTarget.failedGrowth fail rfl)
    rintro _ _ ⟨atSave,value⟩
    rw [join] at atSave
    apply Quiet.reaches (atSave.save save rfl room value)
    exact fun _ _ hit => hit

#print axioms InFrame.grow

end LeanExe.X86.Execution
