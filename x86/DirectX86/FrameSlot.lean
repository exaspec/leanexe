module

public import DirectX86.FrameTravel
public import DirectX86.SlotMatch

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

def Still (a b : IntRegs) :=
  ∀ g, g = .rsp ∨ g = .r12 ∨ g = .r13 ∨ Protected g → b.gpr.get g = a.gpr.get g

theorem Still.refl {a : IntRegs} : Still a a := fun _ _ => rfl

theorem Still.of_keeps (h : Keeps a b) : Still a b := by
  rintro g (rfl | rfl | rfl | protectedReg)
  · exact h _ (by decide) (by decide)
  · exact h _ (by decide) (by decide)
  · exact h _ (by decide) (by decide)
  · exact h.retains _ protectedReg

theorem InFrame.next (r : InFrame F st ws p y) (keep : Still y.a b)
    (df : b.flags.df = y.a.flags.df) (rip : b.rip = pc s.code q) :
    InFrame F st ws q ⟨b,y.v,y.f⟩ := by
  obtain ⟨⟨back,data,world,admits,cells,sp,inst,vec,ret,flag,fp⟩,_⟩ := r
  exact ⟨⟨back,data,world,admits,cells,(keep _ (.inl rfl)).trans sp,
    (keep _ (.inr (.inl rfl))).trans inst,(keep _ (.inr (.inr (.inl rfl)))).trans vec,
    ret.trans (fun g h => keep g (.inr (.inr (.inr h)))),df.trans flag,fp⟩,rip⟩

theorem InFrame.readSlot (r : InFrame F st ws p y) (g : Gpr) (which : g = .rax ∨ g = .rcx)
    (load : matchesOp (text im) p 8 (Slot.load g (disp i)) = true)
    (lt : i < size/8) :
    Reaches X (fun a v => InFrame F st ws (p+8) ⟨a,v,y.f⟩ ∧
      a.gpr = y.a.gpr.set g (ws i).toBitVec) 1 y.a y.v := by
  have cells := r.1.cells
  obtain ⟨aligned,low⟩ := cells.limits lt
  refine Slot.step cells.text cells.low load r.2 fun _ _ _ plain restart =>
    loadWord (value := (ws i).toBitVec) plain restart (by rw [r.1.rsp]; rfl)
      aligned low (cells.data i lt _ (.inl rfl)) ?_
  rw [Reaches]
  refine ⟨r.next (.of_keeps ?_) rfl rfl,rfl⟩
  intro k ne nc
  rcases which with rfl | rfl <;> simp [IntRegs.set,Table.get_set,ne,nc]

theorem InFrame.getA (r : InFrame F st ws first.code.size y)
    (op : Seen view (Native.loadA i) first () last) (image : view.image = im)
    (room : view.slots ≤ size/8) :
    Reaches X (fun a v => InFrame F st ws last.code.size ⟨a,v,y.f⟩ ∧
      a.gpr.get .rax = (ws i).toBitVec) 1 y.a y.v := by
  subst im
  obtain ⟨lt,load,stop⟩ := op.loadA
  rw [stop]
  refine (r.readSlot .rax (.inl rfl) load (Nat.lt_of_lt_of_le lt room)).mono ?_
  rintro b w ⟨atPC,regs⟩
  exact ⟨atPC,by rw [regs,Table.get_set_self]⟩

theorem InFrame.getC (r : InFrame F st ws first.code.size y)
    (op : Seen view (Native.loadC i) first () last) (image : view.image = im)
    (room : view.slots ≤ size/8) :
    Reaches X (fun a v => InFrame F st ws last.code.size ⟨a,v,y.f⟩ ∧
      a.gpr.get .rcx = (ws i).toBitVec ∧ a.gpr.get .rax = y.a.gpr.get .rax) 1 y.a y.v := by
  subst im
  obtain ⟨lt,load,stop⟩ := op.loadC
  rw [stop]
  refine (r.readSlot .rcx (.inr rfl) load (Nat.lt_of_lt_of_le lt room)).mono ?_
  rintro b w ⟨atPC,regs⟩
  exact ⟨atPC,by rw [regs,Table.get_set_self],by simp [regs,Table.get_set]⟩

theorem InFrame.save (r : InFrame F st ws first.code.size y)
    (op : Seen view (Native.saveA i) first () last) (image : view.image = im)
    (room : view.slots ≤ size/8) (val : y.a.gpr.get .rax = value.toBitVec) :
    Reaches X (fun a v => InFrame F st (put ws i value) last.code.size ⟨a,v,y.f⟩)
      1 y.a y.v := by
  subst im
  obtain ⟨lt,save,stop⟩ := op.saveA
  have lt := Nat.lt_of_lt_of_le lt room
  have cells := r.1.cells
  obtain ⟨aligned,low⟩ := cells.limits lt
  refine Slot.step cells.text cells.low save r.2 fun _ _ _ plain restart =>
    storeWord (value := (ws i).toBitVec) plain restart (by rw [r.1.rsp]; rfl)
      aligned low (cells.data i lt _ (.inr rfl)) ?_
  rw [Reaches,stop]
  refine ⟨r.1.scratch ?_ ?_ r.1.rsp rfl rfl .refl rfl r.1.fp,rfl⟩
  · simpa only [val,updated] using cells.outside lt value
  · simpa only [val,updated] using cells.update lt value

#print axioms InFrame.getA
#print axioms InFrame.getC
#print axioms InFrame.save

end LeanExe.X86.Execution
