module

public import DirectX86.FrameBranch
public import DirectX86.WordDF
public import DirectX86.GeneralOps
public import DirectX86.GlobalRule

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

open Sim _root_.X86.Insn

variable {insn : Instr} {bytes : List UInt8}

theorem InFrame.setReg {reg : Gpr} {eval : Table Gpr U64 → U64}
    (here : InFrame F st ws p y) (code : Slice im p bytes)
    (enc : bytes.map UInt8.toBitVec ∈ Bytes.portable insn)
    (effect : SetsKeepingDF insn reg eval)
    (free : reg = .rax ∨ reg = .rcx ∨ reg = .rdx) :
    Quiet X y fun z => InFrame F st ws (p+bytes.length) z ∧
      z.a.gpr = y.a.gpr.set reg (eval y.a.gpr) ∧ z.f = y.f := by
  have cells := here.1.cells
  have run : Reaches X (fun r v => InFrame F st ws (p+bytes.length) ⟨r,v,y.f⟩ ∧
      r.gpr = y.a.gpr.set reg (eval y.a.gpr)) 1 y.a y.v := by
    refine Slot.step cells.text cells.low (code.matches enc) here.2 fun _ _ _ _ _ =>
      effect _ _ _ _ fun f df => ?_
    rw [Reaches]
    refine ⟨here.next ?_ df rfl,rfl⟩
    intro g h
    have ne : g ≠ reg := by
      rcases free with rfl|rfl|rfl <;> rintro rfl <;> simp [Protected] at h
    simp [IntRegs.set,Table.get_set,ne]
  exact Quiet.reaches run fun _ _ h => ⟨h.1,h.2,rfl⟩

theorem InFrame.jump {l : Label} (here : InFrame F st ws first.code.size y)
    (seen : Seen view (Native.jump l) first () last)
    (image : view.image = im) (mark : LabelAt view l q) :
    Quiet X y fun z => InFrame F st ws q z ∧ z.a.gpr = y.a.gpr ∧ z.f = y.f := by
  subst im
  unfold Native.jump at seen
  have rel := seen.rel.1
  have cells := here.1.cells
  have low : (pc s.code q).toNat < 2^47 := by
    have bound := rel.bound mark
    have fits := cells.low
    exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) (by omega)
  have run : Reaches X (fun r v => InFrame F st ws q ⟨r,v,y.f⟩ ∧
      r.gpr = y.a.gpr) 1 y.a y.v := by
    refine Slot.step cells.text cells.low (rel.jump mark s.code) here.2 fun _ _ _ _ _ => ?_
    apply Slot.jumpTo <;> dsimp only <;> rw [BitVec.add_comm, BitVec.sub_add_cancel]
    · exact low
    · rw [Reaches]
      exact ⟨here.next .refl rfl rfl,rfl⟩
  exact Quiet.reaches run fun _ _ h => ⟨h.1,h.2,rfl⟩

theorem InFrame.testA (r : InFrame F st ws first.code.size y)
    (seen : Seen view (Native.raw [0x48,0x85,0xc0]) first () last)
    (image : view.image = im) :
    Reaches X (fun a v => InFrame F st ws last.code.size ⟨a,v,y.f⟩ ∧
      a.gpr = y.a.gpr ∧ a.flags.sf = (y.a.gpr.get .rax).msb) 1 y.a y.v := by
  subst im
  obtain ⟨code,pos⟩ := seen.raw
  have enc := code.matches (op := User.testSelf .rax) (by decide +kernel)
  have cells := r.1.cells
  refine Slot.step cells.text cells.low enc r.2 fun _ _ _ _ _ => testFlags fun _ _ sf df => ?_
  rw [Reaches,pos]
  exact ⟨r.next .refl df rfl,rfl,sf⟩

#print axioms InFrame.setReg
#print axioms InFrame.jump
#print axioms InFrame.testA

end LeanExe.X86.Execution
