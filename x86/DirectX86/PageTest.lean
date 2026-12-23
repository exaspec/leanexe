module

public import DirectX86.PageOps
public import DirectX86.LoadHead
public import DirectX86.FrameAccess
public import DirectX86.PageRange
public import DirectX86.InvokeRange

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

open _root_.X86.Insn

theorem truncate32 (d : UInt32) :
    (d.toUInt64.toBitVec.setWidth 32).setWidth 64 = d.toUInt64.toBitVec := by
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_setWidth]

theorem InFrame.testGrowth (r : InFrame F st ws first.code.size y)
    (seen : Seen view (Native.raw pageTest) first () last)
    (image : view.image = im)
    (delta : UInt32) (rax : y.a.gpr.get .rax = delta.toUInt64.toBitVec) :
    Reaches X (fun a v => InFrame F st ws last.code.size ⟨a,v,y.f⟩ ∧
      a.gpr.get .rax = Bits.ofNat 64 (st.mem.pages+delta.toNat) ∧
      a.gpr.get .rcx = Bits.ofNat 64 st.mem.pages ∧
      (Cond.above.holds a.flags = true ↔ capacity m < st.mem.pages+delta.toNat)) 4 y.a y.v := by
  subst im
  obtain ⟨bytes,pos⟩ := seen.raw
  obtain ⟨low,rest⟩ := Slice.split (xs := [0x89,0xc0])
    (ys := [0x49,0x8b,0x4c,0x24,8,0x48,0x01,0xc8,0x49,0x3b,0x44,0x24,16]) bytes
  obtain ⟨read,rest⟩ := Slice.split (xs := [0x49,0x8b,0x4c,0x24,8])
    (ys := [0x48,0x01,0xc8,0x49,0x3b,0x44,0x24,16]) rest
  obtain ⟨add,cmp⟩ := Slice.split (xs := [0x48,0x01,0xc8])
    (ys := [0x49,0x3b,0x44,0x24,16]) rest
  have clean := low.matches (op := truncateA) (by decide +kernel)
  have grab := read.matches (op := Bounds.readData .rcx .r12 8) (by decide +kernel)
  have plus := add.matches (op := User.alu .add .b64 .rax .rcx) (by decide +kernel)
  have compare := cmp.matches (op := compareCap) (by decide +kernel)
  have cells := r.1.cells
  have count := (r.1.header (d := 8) (by decide) (by decide) r.1.data.pages).1
  have cap := (r.1.header (d := 16) (by decide) (by decide) r.1.data.cap).1
  refine Slot.step cells.text cells.low clean r.2 fun _ _ _ _ _ => Slot.truncate ?_
  refine Slot.step cells.text cells.low grab rfl fun _ _ _ plain restart =>
    Bounds.read plain restart ?_ count.1 count.2.1 count.2.2 ?_
  · simp [IntRegs.set,Table.get_set]
  refine Slot.step cells.text cells.low plus rfl fun _ _ _ _ _ => GPR.add64 .rax .rcx _ _ _ _
    fun f df => ?_
  refine Slot.step cells.text cells.low compare rfl fun _ _ _ plain restart =>
    compareCapacity (cap := Bits.ofNat 64 (capacity m)) plain restart ?_ ?_ ?_ ?_
  · simpa [IntRegs.set,Table.get_set] using cap.1
  · simpa [IntRegs.set,Table.get_set] using cap.2.1
  · simpa [IntRegs.set,Table.get_set] using cap.2.2
  rw [Reaches,pos]
  refine ⟨r.next (.of_keeps ?_) ?_ rfl,?_,?_,?_⟩
  · intro g ne nc
    simp [IntRegs.set,Table.get_set,ne,nc]
  · exact df
  · simp [IntRegs.set,Table.get_set,rax,Bits.ofNat,BitVec.ofNat_add,BitVec.add_comm]
    exact Bounds.widen delta
  · simp [IntRegs.set,Table.get_set]
  · simpa [IntRegs.set,Table.get_set,rax,truncate32] using
      grow_above delta r.1.data.toShape.pages_le (capacity_le m) f

#print axioms InFrame.testGrowth

end LeanExe.X86.Execution
