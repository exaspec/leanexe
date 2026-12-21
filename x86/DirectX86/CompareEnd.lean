module

public import DirectX86.Effective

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

variable {addr d : UInt32} {width : UInt8}

open _root_.X86.Insn

theorem InFrame.compareEnd (r : InFrame F st ws first.code.size y)
    (seen : Seen view (Native.raw Interval.compareEnd) first () last)
    (image : view.image = im)
    (rcx : y.a.gpr.get .rcx = Bounds.endAddr addr d width) :
    Reaches X (fun a v => InFrame F st ws last.code.size ⟨a,v,y.f⟩ ∧
      a.gpr.get .rax = y.a.gpr.get .rax ∧
      (Cond.above.holds a.flags = true ↔
        addr.toNat + d.toNat + width.toNat > st.mem.pages * 65536)) 3 y.a y.v := by
  subst im
  obtain ⟨bytes,pos⟩ := seen.raw
  obtain ⟨read,rest⟩ := Slice.split (xs := [0x49,0x8b,0x54,0x24,8])
    (ys := [0x48,0xc1,0xe2,16,0x48,0x39,0xd1]) bytes
  obtain ⟨shift,cmp⟩ := Slice.split (xs := [0x48,0xc1,0xe2,16]) (ys := [0x48,0x39,0xd1]) rest
  have grab := read.matches (op := Bounds.readData .rdx .r12 8) (by decide +kernel)
  have mul := shift.matches (op := Bounds.pageShift) (by decide +kernel)
  have compare := cmp.matches (op := Bounds.cmp) (by decide +kernel)
  have cells := r.1.cells
  have count := (r.1.header (d := 8) (by decide) (by decide) r.1.data.pages).1
  refine Slot.step cells.text cells.low grab r.2 fun _ _ _ plain restart =>
    Bounds.read plain restart rfl count.1 count.2.1 count.2.2 ?_
  refine Slot.step cells.text cells.low mul rfl fun _ _ _ _ _ =>
    Bounds.pageShift_df _ _ _ _ fun f df => ?_
  refine Slot.step cells.text cells.low compare rfl fun _ _ _ _ _ => Bounds.compares ?_
  rw [Reaches,pos]
  refine ⟨r.next ?_ ?_ rfl,?_,?_⟩
  · intro g fixed
    have ne : g ≠ .rdx := by rintro rfl; simp [Protected] at fixed
    simp [IntRegs.set,Table.get_set,ne]
  · exact df
  · simp [IntRegs.set,Table.get_set]
  · simpa [IntRegs.set,Table.get_set,rcx,Bounds.limit] using
      Bounds.taken addr d width r.1.data.toShape.pages_le f

theorem InFrame.addBase (r : InFrame F st ws first.code.size y)
    (seen : Seen view (Native.raw [0x49,0x03,0x04,0x24]) first () last)
    (image : view.image = im) :
    Reaches X (fun a v => InFrame F st ws last.code.size ⟨a,v,y.f⟩ ∧
      a.gpr.get .rax = y.a.gpr.get .rax + s.instancePtr.heap) 1 y.a y.v := by
  subst im
  obtain ⟨bytes,pos⟩ := seen.raw
  have add := bytes.matches (op := Bounds.relocate) (by decide +kernel)
  have cells := r.1.cells
  have ptr := (r.1.header (d := 0) (by decide) (by decide) r.1.data.base).1
  have ptr' : Bounds.Readable X y.v (y.a.gpr.get .r12) s.instancePtr.heap := by
    simpa using ptr
  refine Slot.step cells.text cells.low add r.2 fun _ _ _ plain restart =>
    Bounds.relocate_df plain restart rfl ptr'.1 ptr'.2.1 ptr'.2.2 fun f df => ?_
  rw [Reaches,pos]
  refine ⟨r.next (.of_keeps ?_) df rfl,?_⟩
  · intro g ne _
    simp [IntRegs.set,Table.get_set,ne]
  · simp [IntRegs.set,Table.get_set]

#print axioms InFrame.compareEnd
#print axioms InFrame.addBase

end LeanExe.X86.Execution
