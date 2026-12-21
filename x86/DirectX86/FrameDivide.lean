module

public import DirectX86.DivideWord
public import DirectX86.GeneralOps
public import DirectX86.FrameBranch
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

theorem InFrame.quotient (r : InFrame F st ws first.code.size y)
    (seen : Seen view (raw [0x31,0xd2,0x48,0xf7,0xf1]) first () last)
    (image : view.image = im)
    (n d : UInt64) (nz : d ≠ 0) (rax : y.a.gpr.get .rax = n.toBitVec)
    (rcx : y.a.gpr.get .rcx = d.toBitVec) :
    Reaches X (fun a v => InFrame F st ws last.code.size ⟨a,v,y.f⟩ ∧
      a.gpr.get .rax = (n/d).toBitVec ∧ a.gpr.get .rdx = (n%d).toBitVec) 2 y.a y.v := by
  subst im
  obtain ⟨code,pos⟩ := seen.raw
  obtain ⟨zero,div⟩ := Slice.split (xs := [0x31,0xd2]) (ys := [0x48,0xf7,0xf1]) code
  have clear := zero.matches (op := User.alu .xor .b32 .rdx .rdx) (by decide +kernel)
  have divide := div.matches (op := divC) (by decide +kernel)
  have cells := r.1.cells
  refine Slot.step cells.text cells.low clear r.2 fun _ _ _ _ _ =>
    GPR.xor32 .rdx _ _ _ _ fun f df => ?_
  refine Slot.step cells.text cells.low divide rfl fun _ _ _ _ _ =>
    divideWord n d nz ?_ ?_ ?_ fun flags keep => ?_
  · simp [IntRegs.set,Table.get_set,rax]
  · simp [IntRegs.set,Table.get_set_self]
  · simp [IntRegs.set,Table.get_set,rcx]
  rw [Reaches,pos]
  refine ⟨r.next ?_ (keep.trans df) rfl,?_,?_⟩
  · rintro g (rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;>
      simp [IntRegs.set,Table.get_set]
  · simp [IntRegs.set,Table.get_set]
  · simp [IntRegs.set,Table.get_set_self]

theorem InFrame.remainder (r : InFrame F st ws first.code.size y)
    (seen : Seen view (raw [0x48,0x89,0xd0]) first () last)
    (image : view.image = im) :
    Reaches X (fun a v => InFrame F st ws last.code.size ⟨a,v,y.f⟩ ∧
      a.gpr.get .rax = y.a.gpr.get .rdx) 1 y.a y.v := by
  subst im
  obtain ⟨code,pos⟩ := seen.raw
  have enc := code.matches (op := _root_.X86.Demo.mov .rax .rdx) (by decide +kernel)
  have cells := r.1.cells
  refine Slot.step cells.text cells.low enc r.2 fun _ _ _ _ _ =>
    SetsKeepingDF.mov _ _ _ _ fun f df => ?_
  rw [Reaches,pos]
  refine ⟨r.next (.of_keeps ?_) df rfl,?_⟩
  · intro g ne _
    simp [IntRegs.set,Table.get_set,ne]
  · simp [IntRegs.set,Table.get_set_self]

#print axioms InFrame.quotient
#print axioms InFrame.remainder

end LeanExe.X86.Execution
