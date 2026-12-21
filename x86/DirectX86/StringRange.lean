module

public import DirectX86.StringAdvance
public import DirectX86.BodyInterval

@[expose] public section

namespace LeanExe.X86.Memory.String
open _root_.X86 _root_.X86.User _root_.X86.User.WpEnv _root_.X86.Insn

set_option maxRecDepth 12000

open Slot
variable {r : Regs} {i n : Nat} {p v q : U64} {kind : AccessKind} {j : StringInstr}
variable {fromPtr : Option U64} {vals ws : Words}
variable {us : Words}
open _root_.X86.Demo Dispatch
variable {X : Setting} {base count : Nat} {code : List Byte} {V W : MachineView}

theorem replaceRange
    (before : Cells X base code q count ws V) (lt : i < count) (room : i+n ≤ count)
    (slice : Cells X base code (addr q i) n (fromSlot us i) W)
    (out : Outside X (addr q i) n V W)
    (keep : ∀ j, j < count → (j < i ∨ i+n ≤ j) → us j = ws j) :
    Cells X base code q count us W ∧ Outside X q count V W := by
  have ai := before.address lt
  refine ⟨⟨slice.apart,before.before,before.aligned,before.room,slice.text,?_⟩,
    out.widen (by omega) (by omega)⟩
  intro j hj kind access
  by_cases apart : j < i ∨ i+n ≤ j
  · rw [keep _ hj apart]
    refine out.keep (before.data _ hj kind access) ?_
    change (addr q j).toNat + 8 ≤ (addr q i).toNat ∨ (addr q i).toNat + 8*n ≤ (addr q j).toNat
    rw [before.address hj]
    omega
  · have held := slice.data (j-i) (by omega) kind access
    rwa [addr_addr,fromSlot,Nat.add_sub_of_le (show i ≤ j by omega)] at held

theorem Area.suffix (area : Area X base code fromPtr q count vals (Copy.placed ws vals i) V)
    (lt : i < count) :
    Area X base code (shiftPtr fromPtr i) (addr q i) (count-i) (fromSlot vals i) (fromSlot ws i) V := by
  have eq : fromSlot (Copy.placed ws vals i) i = fromSlot ws i := by
    funext j
    simp [fromSlot,Copy.placed]
  have pos : 0 < count-i := by omega
  have room : i + (count-i) ≤ count := by omega
  refine ⟨eq ▸ area.dest.vector pos room,fun p ptr => ?_⟩
  obtain ⟨src,hp,rfl⟩ := Option.map_eq_some_iff.mp ptr
  obtain ⟨c,sep⟩ := area.src src hp
  refine ⟨c.vector pos room,?_⟩
  rw [area.dest.address lt,c.address lt]
  omega

theorem Area.extend (area : Area X base code fromPtr q count vals (Copy.placed ws vals i) V)
    (lt : i < count)
    (suffix : Area X base code (shiftPtr fromPtr i) (addr q i) (count-i) (fromSlot vals i)
      (Copy.placed us (fromSlot vals i) n) W)
    (out : Outside X (addr q i) (count-i) V W) :
    Outside X q count V W ∧ ∃ after, Area X base code fromPtr q count vals (Copy.placed after vals (i+n)) W := by
  let after : Words := fun j => us (j-i)
  have eq : Copy.placed us (fromSlot vals i) n =
      fromSlot (Copy.placed after vals (i+n)) i := by
    funext j
    simp [fromSlot,Copy.placed,after]
  have slice := suffix.dest
  rw [eq] at slice
  obtain ⟨dest,outside⟩ := replaceRange area.dest lt (by omega) slice out (by
    intro j hj separate
    have less : j < i := by omega
    simp [Copy.placed,less,show j < i+n by omega])
  refine ⟨outside,after,dest,fun p hp => ?_⟩
  obtain ⟨input,sep⟩ := area.src p hp
  exact ⟨outside.cells input area.dest.before sep,sep⟩

theorem Area.complete (area : Area X base code fromPtr q count vals (Copy.placed ws vals count) V) :
    Area X base code fromPtr q count vals (Copy.placed us vals count) V := by
  refine ⟨{area.dest with data := ?_},area.src⟩
  intro j hj kind access
  simpa only [Copy.placed,ite_eq_left hj] using area.dest.data j hj kind access

theorem addr_zero (p : U64) : addr p 0 = p := by
  simp [addr,disp,Bits.ofNat]

theorem ptr_zero : shiftPtr fromPtr 0 = fromPtr := by
  cases fromPtr <;> simp [shiftPtr,addr_zero]

theorem operation_same : ins (shiftPtr fromPtr i) = ins fromPtr := by cases fromPtr <;> rfl

theorem set_same {gs : Table Gpr U64} {g : Gpr} {v : U64} (eq : gs.get g = v) :
    gs.set g v = gs := by
  refine Table.ext _ _ fun key => ?_
  simp only [Table.get_set,beq_iff_eq]
  split
  · subst key; exact eq.symm
  · rfl

theorem Registers.same (regs : Registers r fromPtr q count vals) :
    String.advance r fromPtr q count 0 = r := by
  have cx : BitVec.ofNat 64 count = r.gpr.get .rcx := by
    rw [← regs.cx,BitVec.ofNat_toNat,BitVec.setWidth_eq]
  have eq : afterGpr r.gpr fromPtr q count 0 = r.gpr := by
    cases fromPtr with
    | none =>
      simp only [afterGpr,laterGpr,Nat.sub_zero,addr_zero,set_same regs.di,set_same cx.symm]
    | some p =>
      simp only [afterGpr,laterGpr,Nat.sub_zero,addr_zero,set_same (regs.si p rfl),
        set_same regs.di,set_same cx.symm]
  rw [String.advance,eq]

#print axioms Area.extend
#print axioms Area.suffix
#print axioms Registers.same

end LeanExe.X86.Memory.String
