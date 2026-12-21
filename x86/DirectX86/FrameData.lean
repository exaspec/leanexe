module

public import DirectX86.FrameSlot
public import DirectX86.StoreOps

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


def Site.inside (s : Site) (m : Wasm.Module) (i : Nat) :=
  ∃ r ∈ s.instancePtr.regions m, r.contains i

theorem InFrame.change (r : InFrame F st ws p y) (writes : Writes X P y.v w)
    (inside : ∀ i, P i → s.inside m i)
    (data : Data m X s.instancePtr t w F.balance)
    (same : t.host = st.host) :
    InFrame F t ws q ⟨{y.a with rip := pc s.code q},w,y.f⟩ := by
  have owned : ∀ i, P i → s.owned m i := by
    intro i hit
    obtain ⟨reg,mem,has⟩ := inside i hit
    exact ⟨reg,.tail _ (.tail _ mem),has⟩
  have away : clear P s.stack := by
    intro i stack hit
    obtain ⟨reg,mem,has⟩ := inside i hit
    exact (F.placed.stack (.tail _ mem)).exclude stack has
  have saved : clear P F.layout.saves := by
    intro i hit
    apply away
    have := F.layout.bottom
    have := F.layout.base
    have := F.layout.top
    simp only [Region.contains,Site.stack,StackMap.saves] at hit ⊢
    omega
  obtain ⟨back,_,world,admits,cells,sp,inst,vec,keep,df,fp⟩ := r.1
  refine ⟨⟨back.change writes owned saved,data,?_,same.symm ▸ admits,
    writes.cells cells ?_ ?_,sp,inst,vec,keep,df,fp⟩,rfl⟩
  · rw [same]
    exact (writes.weaken owned).preserves F.stable F.clean world
  · rw [text_size]
    exact fun i hit bad => F.placed.text i hit (owned _ bad)
  · intro i hit
    apply away
    have := F.layout.bottom
    have := F.layout.base
    have := F.layout.top
    simp only [Region.contains,Site.stack] at hit ⊢
    omega

open Bounds

theorem Resident.header (r : Resident F st ws y) {d value : U64}
    (aligned : d.toNat % 8 = 0) (range : d.toNat + 8 ≤ 48)
    (held : word X y.v (s.instancePtr.base.toNat+d.toNat) value) :
    Writable X y.v (y.a.gpr.get .r12 + d) value := by
  have low := F.placed.instance_low
  have al := F.placed.instance_align
  have pos : (y.a.gpr.get .r12 + d).toNat = s.instancePtr.base.toNat+d.toNat := by
    rw [r.instanceReg]
    exact Nat.mod_eq_of_lt (by omega : s.instancePtr.base.toNat+d.toNat < 2^64)
  unfold Writable Readable
  rw [pos]
  exact ⟨⟨by omega,by omega,held _ (.inl rfl)⟩,held _ (.inr rfl)⟩

theorem Placed.globalCell (place : Placed s m im) {old : U64}
    (lt : i < m.globals.length) (held : word X v (s.instancePtr.globals.toNat+8*i) old) :
    (addr s.instancePtr.globals i).toNat = s.instancePtr.globals.toNat+8*i ∧
    Writable X v (addr s.instancePtr.globals i) old := by
  have low : s.instancePtr.globals.toNat + 8*m.globals.length < 2^47 :=
    place.low (s.globals m) (by simp [Site.regions,Site.globals,Instance.regions])
  have al := place.aligned (s.globals m) (by simp [Site.globals,Instance.regions])
    (by simp only [Site.globals]; omega)
  change s.instancePtr.globals.toNat % 8 = 0 at al
  have pos : (addr s.instancePtr.globals i).toNat = s.instancePtr.globals.toNat+8*i := by
    change BitVec.toNat s.instancePtr.globals + 8*m.globals.length < 2^47 at low
    simp [addr,disp,Bits.ofNat,Bits.toNat,BitVec.toNat_add]
    omega
  unfold Writable Readable
  rw [pos]
  exact ⟨rfl,⟨by omega,by omega,held _ (.inl rfl)⟩,held _ (.inr rfl)⟩

#print axioms InFrame.change
#print axioms Resident.header
#print axioms Placed.globalCell

end LeanExe.X86.Execution
