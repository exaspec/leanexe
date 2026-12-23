module

public import DirectX86.FrameSlot
public import DirectX86.Remainder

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

open _root_.X86.Insn _root_.X86.Encode _root_.X86.Decode _root_.X86.User.WpEnv

theorem InFrame.jcc {l : Label} (r : InFrame F st ws first.code.size y) (cond : Cond)
    (seen : Seen view (Native.jcc (condCode cond).toUInt8 l) first () last)
    (image : view.image = im) (mark : LabelAt view l q) :
    Reaches X (fun a v => InFrame F st ws (if cond.holds y.a.flags then q else last.code.size)
      ⟨a,v,y.f⟩ ∧ a.gpr = y.a.gpr ∧ a.flags = y.a.flags) 1 y.a y.v := by
  subst im
  unfold Native.jcc at seen
  obtain ⟨rel,after⟩ := seen.rel
  have enc := rel.branch cond mark s.code
  have cells := r.1.cells
  have dest : (pc s.code (first.code.size+6) +
      (pc s.code q - pc s.code (first.code.size+6))).toNat < 2^47 := by
    rw [BitVec.add_comm,BitVec.sub_add_cancel]
    have := rel.bound mark
    have := cells.low
    exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) (by omega)
  refine Slot.step cells.text cells.low enc r.2 fun _ _ _ _ _ => .jcc dest (fun yes => ?_) fun no => ?_
  · change cond.holds y.a.flags = true at yes
    rw [Reaches,ite_eq_left yes]
    refine ⟨r.next .refl rfl ?_,rfl,rfl⟩
    dsimp only
    rw [BitVec.add_comm,BitVec.sub_add_cancel]
  · change cond.holds y.a.flags = false at no
    rw [Reaches,ite_eq_right (Bool.eq_false_iff.mp no),after]
    exact ⟨r.next .refl rfl rfl,rfl,rfl⟩

theorem InFrame.testC (r : InFrame F st ws first.code.size y)
    (seen : Seen view (raw [0x48,0x85,0xc9]) first () last)
    (image : view.image = im) :
    Reaches X (fun a v => InFrame F st ws last.code.size ⟨a,v,y.f⟩ ∧
      a.gpr = y.a.gpr ∧ a.flags.zf = (y.a.gpr.get .rcx == 0#64)) 1 y.a y.v := by
  subst im
  obtain ⟨code,pos⟩ := seen.raw
  have enc := code.matches (op := User.testSelf .rcx) (by decide +kernel)
  have cells := r.1.cells
  refine Slot.step cells.text cells.low enc r.2 fun _ _ _ _ _ => testDF fun _ zf df => ?_
  rw [Reaches,pos]
  exact ⟨r.next .refl df rfl,rfl,zf⟩

#print axioms InFrame.jcc
#print axioms InFrame.testC

end LeanExe.X86.Execution
