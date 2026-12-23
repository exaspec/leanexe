module

public import DirectX86.GlobalData
public import DirectX86.GlobalRange
public import DirectX86.FrameAccess
public import DirectX86.ReadNarrow
public import DirectX86.QuietAfter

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

open Wasm Native.Typed Sim

variable {ty : ValueType} {val : Value}

theorem InFrame.table (r : InFrame F st ws first.code.size y)
    (seen : Seen view tableLoad first () last) (image : view.image = im) :
    Reaches X (fun a v => InFrame F st ws last.code.size ⟨a,v,y.f⟩ ∧
      a.gpr.get .rcx = s.instancePtr.globals) 1 y.a y.v := by
  subst im
  obtain ⟨code,after⟩ := seen.raw
  have enc := code.matches (op := Bounds.readData .rcx .r12 24) (by decide +kernel)
  have ptr := r.1.header (d := 24) (by decide) (by decide) r.1.data.table
  rw [after]
  refine (r.loadWordAt enc (by simp [Free,Protected]) rfl ptr.1).mono ?_
  rintro b w ⟨here,regs⟩
  exact ⟨here,by rw [regs,Table.get_set_self]⟩

theorem InFrame.getGlobal (r : InFrame F st ws first.code.size y)
    (seen : Seen view (Native.global i j false ty) first () last)
    (image : view.image = im) (room : view.slots ≤ size/8)
    (hit : st.globals.globals[i]? = some val) (ok : hasType val ty) :
    Quiet X y (InFrame F st (put ws j (bits val)) last.code.size) := by
  subst im
  obtain ⟨_,_,_,load,enc,pos,narrow,save⟩ := seen.globalGet
  apply Quiet.after (r.table load rfl)
  rintro b w ⟨here,ptr⟩
  obtain ⟨old,rep,held⟩ := here.1.data.global i _ hit
  have lt := (List.getElem?_eq_some_iff.mp hit).1
  rw [here.1.data.toShape.length] at lt
  obtain ⟨_,slot⟩ := F.placed.globalCell lt held
  have addrEq : b.gpr.get .rcx + disp i = addr s.instancePtr.globals i := by rw [ptr]; rfl
  apply Quiet.after (here.loadWordAt enc (by simp [Free,Protected]) addrEq slot.1)
  rintro a v ⟨atPC,regs⟩
  rw [← pos] at atPC
  have raw : Represents (a.gpr.get .rax) val := by rw [regs,Table.get_set_self]; exact rep
  have cells := atPC.1.cells
  apply Quiet.after (narrow.narrowed (r := a) atPC.2 cells.low cells.text ok raw)
  rintro d _ ⟨rip,rax,keep,df,rfl⟩
  apply Quiet.reaches ((atPC.next (.of_keeps keep) df rip).save save rfl room rax)
  exact fun _ _ hit => hit

theorem InFrame.setGlobal (r : InFrame F st ws first.code.size y)
    (seen : Seen view (Native.global i j true ty) first () last)
    (image : view.image = im) (room : view.slots ≤ size/8)
    (lt : i < m.globals.length) (shape : Shape m (Fuel.replace st i val))
    (value : Represents (ws j).toBitVec val) :
    Quiet X y (InFrame F (Fuel.replace st i val) ws last.code.size) := by
  subst im
  obtain ⟨_,_,load,read,enc,pos⟩ := seen.globalSet
  apply Quiet.after (r.table load rfl)
  rintro b w ⟨here,ptr⟩
  obtain ⟨bound,slot,atNext⟩ := read.loadA
  apply Quiet.after (here.readSlot .rax (.inl rfl) slot (Nat.lt_of_lt_of_le bound room))
  rintro a v ⟨atPC,regs⟩
  rw [← atNext] at atPC
  have id : i < st.globals.globals.length := atPC.1.data.toShape.length.symm ▸ lt
  obtain ⟨old,_,held⟩ := atPC.1.data.global _ _ (List.getElem?_eq_getElem id)
  obtain ⟨address,cell⟩ := F.placed.globalCell lt held
  have addrEq : a.gpr.get .rcx + disp i = addr s.instancePtr.globals i := by
    simp [regs,Table.get_set,ptr,addr]
  rw [pos]
  refine Quiet.reaches (atPC.storeWordAt (t := Fuel.replace st i val)
    enc addrEq cell ?_ rfl ?_) (fun _ _ hit => hit.1)
  · rw [address]
    intro k lo hi
    exact ⟨s.globals m,by simp [Site.globals,Instance.regions],Site.inTable lt lo hi⟩
  · rw [address]
    intro u write stored
    refine atPC.1.data.setGlobal F.placed write lt shape ?_ stored
    rw [regs,Table.get_set_self]
    exact value

#print axioms InFrame.getGlobal
#print axioms InFrame.setGlobal

end LeanExe.X86.Execution
