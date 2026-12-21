module

public import DirectX86.PageData
public import DirectX86.StatusPath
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

open Sim

theorem InFrame.go (r : InFrame F st ws first.code.size y)
    (seen : Seen view (Native.jump i) first () last) (image : view.image = im)
    (target : LabelAt view i q) :
    Reaches X (fun a v => InFrame F st ws q ⟨a,v,y.f⟩ ∧ a.gpr = y.a.gpr) 1 y.a y.v := by
  subst im
  unfold Native.jump at seen
  have cells := r.1.cells
  refine (seen.rel.1.jumps target r.2 cells.low cells.text).mono ?_
  rintro b w ⟨rip,regs,df,rfl⟩
  exact ⟨r.next (fun _ _ => by rw [regs]) df rip,regs⟩

theorem InFrame.failedGrowth (r : InFrame F st ws first.code.size y)
    (seen : Seen view (Native.raw failGrow) first () last) (image : view.image = im) :
    Reaches X (fun a v => InFrame F st ws last.code.size ⟨a,v,y.f⟩ ∧
      a.gpr.get .rax = (0xffffffff : UInt32).toUInt64.toBitVec) 1 y.a y.v := by
  subst im
  obtain ⟨bytes,pos⟩ := seen.raw
  have enc := bytes.matches (op := imm .rax 0xffffffff) (by decide +kernel)
  have cells := r.1.cells
  refine Slot.step cells.text cells.low enc r.2 fun _ _ _ _ _ => setImm ?_
  rw [Reaches,pos]
  refine ⟨r.next (.of_keeps ?_) rfl rfl,?_⟩
  · intro g ne _
    simp [IntRegs.set,Table.get_set,ne]
  · simp only [IntRegs.set,Table.get_set_self]
    rfl

theorem InFrame.pageCount (r : InFrame F st ws first.code.size y)
    (seen : Seen view (Native.pages i false) first () last) (image : view.image = im)
    (room : view.slots ≤ size/8) :
    Quiet X y (InFrame F st (put ws i st.mem.pages.toUInt32.toUInt64) last.code.size) := by
  subst im
  obtain ⟨_,read,save⟩ := seen.pageCount
  obtain ⟨bytes,pos⟩ := read.raw
  have enc := bytes.matches (op := Bounds.readData .rax .r12 8) (by decide +kernel)
  have cell := (r.1.header (d := 8) (by decide) (by decide) r.1.data.pages).1
  apply Quiet.after (r.loadWordAt enc (by simp [Free,Protected]) rfl cell)
  rintro _ _ ⟨here,regs⟩
  rw [← pos] at here
  apply Quiet.reaches (here.save (value := st.mem.pages.toUInt32.toUInt64) save rfl room
    (by rw [regs,Table.get_set_self]; exact pageBits r.1.data.toShape.pages_le))
  exact fun _ _ hit => hit

#print axioms InFrame.go
#print axioms InFrame.pageCount
#print axioms InFrame.failedGrowth

end LeanExe.X86.Execution
