module

public import DirectX86.CallBytesRun
public import DirectX86.FrameSlot
public import DirectX86.Offset
public import DirectX86.GeneralOps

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

set_option maxRecDepth 12000

theorem InFrame.copyCount (r : InFrame F st ws p y)
    (bytes : Slice im p ([0xb9] ++ Native.word n)) (fits : n < 2^32) :
    Reaches X (fun b v => InFrame F st ws (p+5) ⟨b,v,y.f⟩ ∧ v = y.v ∧
      b.gpr = y.a.gpr.set .rcx (BitVec.ofNat 64 n)) 1 y.a y.v := by
  have enc := bytes.matches (op := Dispatch.imm .rcx (BitVec.ofNat 32 n)) (by
    rw [List.map_append,Bytes.word_map fits]
    exact Bytes.offset _)
  have cells := r.1.cells
  refine Slot.step cells.text cells.low enc r.2 fun _ _ _ _ _ => setImm ?_
  rw [Reaches]
  have ext : (BitVec.ofNat 32 n).setWidth 64 = BitVec.ofNat 64 n := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_setWidth,BitVec.toNat_ofNat,Nat.mod_eq_of_lt fits]
  refine ⟨r.next (.of_keeps ?_) rfl rfl,rfl,by rw [← ext]; rfl⟩
  intro g _ ne
  simp [IntRegs.set,Table.get_set,ne]

theorem InFrame.startInputs (r : InFrame F st ws p y)
    (bytes : Slice im p [0x48,0x89,0xe7]) :
    Reaches X (fun b v => InFrame F st ws (p+3) ⟨b,v,y.f⟩ ∧ v = y.v ∧
      b.gpr.get .rdi = F.layout.bp ∧ b.gpr.get .rsi = y.a.gpr.get .rsi) 1 y.a y.v := by
  have enc := bytes.matches (op := _root_.X86.Demo.mov .rdi .rsp) (by decide +kernel)
  have cells := r.1.cells
  refine Slot.step cells.text cells.low enc r.2 fun _ _ _ _ _ => SetsKeepingDF.mov _ _ _ _ fun f df => ?_
  rw [Reaches]
  refine ⟨r.next ?_ df rfl,rfl,?_,?_⟩
  · rintro g (rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;> simp [IntRegs.set,Table.get_set]
  · simp [IntRegs.set,Table.get_set,r.1.rsp]
  · simp [IntRegs.set,Table.get_set]

theorem InFrame.startOutputs (r : InFrame F st ws p y)
    (bytes : Slice im p ([0x4c,0x89,0xef,0x48,0x8d,0xb4,0x24] ++ Native.word (8*i)))
    (fits : 8*(i+1) < 2^31) :
    Reaches X (fun b v => InFrame F st ws (p+11) ⟨b,v,y.f⟩ ∧ v = y.v ∧
      b.gpr.get .rdi = s.vector ∧ b.gpr.get .rsi = addr F.layout.bp i) 2 y.a y.v := by
  obtain ⟨ptr,index⟩ := Slice.split (xs := [0x4c,0x89,0xef])
    (ys := [0x48,0x8d,0xb4,0x24] ++ Native.word (8*i)) bytes
  have mov := ptr.matches (op := _root_.X86.Demo.mov .rdi .r13) (by decide +kernel)
  have lea := index.matches (op := Link.loadVector i) (by
    rw [List.map_append,Bytes.word_map (by omega),Link.loadVector,← asDisp fits]
    exact Bytes.vector _)
  have cells := r.1.cells
  refine Slot.step cells.text cells.low mov r.2 fun _ _ _ _ _ => SetsKeepingDF.mov _ _ _ _ fun f df => ?_
  refine Slot.step cells.text cells.low lea rfl fun _ _ _ _ _ => vectorMove _ _ _ _ _ fun g dg => ?_
  rw [Reaches]
  refine ⟨r.next ?_ (dg.trans df) rfl,rfl,?_,?_⟩
  · rintro g (rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;> simp [IntRegs.set,Table.get_set]
  · simp [IntRegs.set,Table.get_set,r.1.vectorReg]
  · simp [IntRegs.set,Table.get_set,r.1.rsp]

theorem InFrame.zeroA (r : InFrame F st ws p y)
    (bytes : Slice im p [0x31,0xc0]) :
    Reaches X (fun b v => InFrame F st ws (p+2) ⟨b,v,y.f⟩ ∧ v = y.v ∧
      b.gpr.get .rax = 0 ∧ b.gpr.get .rdi = y.a.gpr.get .rdi) 1 y.a y.v := by
  have enc := bytes.matches (op := User.alu .xor .b32 .rax .rax) (by decide +kernel)
  have cells := r.1.cells
  refine Slot.step cells.text cells.low enc r.2 fun _ _ _ _ _ => GPR.xor32 _ _ _ _ _ fun f df => ?_
  rw [Reaches]
  refine ⟨r.next (.of_keeps ?_) df rfl,rfl,?_,?_⟩
  · intro g ne _
    simp [IntRegs.set,Table.get_set,ne]
  · simp [IntRegs.set,Table.get_set]
  · simp [IntRegs.set,Table.get_set]

#print axioms InFrame.startInputs
#print axioms InFrame.startOutputs
#print axioms InFrame.copyCount
#print axioms InFrame.zeroA

end LeanExe.X86.Execution
