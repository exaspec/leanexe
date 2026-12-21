module

public import DirectX86.FrameExit
public import DirectX86.VectorSlots

@[expose] public section

namespace LeanExe.X86.Execution
open _root_.X86 _root_.X86.User _root_.X86.Demo Dispatch Slot

open Native FrameContract FrameEntry

variable {α : Type} {m : Wasm.Module} {im : Native.Image} {X : Setting} {s : Site}
  {h : Host α} {st t : Wasm.Store α} {i j n off stop size idx : Nat}
  {v w u : MachineView} {a b : IntRegs} {x y : Machine} {P : Nat → Prop}
  {ws us : Words} {args vs : List Wasm.Value} {fn : Wasm.Function}
  {debit p q : Nat} {F : Allocation m im X s h x size debit stop}

open Interval

theorem Resident.output {z : Machine} (r : Resident F st ws y)
    (writes : Writes X s.args.contains y.v z.v)
    (sp : z.a.gpr.get .rsp = F.layout.bp)
    (inst : z.a.gpr.get .r12 = s.instancePtr.base)
    (vec : z.a.gpr.get .r13 = s.vector)
    (keep : Retains y.a z.a) (df : z.a.flags.df = false)
    (fp : z.f.standard) : Resident F st ws z := by
  have inside : ∀ i, s.args.contains i → s.owned m i :=
    fun _ hit => ⟨_,.tail _ List.mem_cons_self,hit⟩
  have separate := F.placed.stack (r := s.args) (by simp)
  refine ⟨r.backing.change writes inside
    (fun _ hit => separate.exclude (F.layout.saves_inside.mem hit)),
    r.data.stable F.placed writes (fun _ e => .inr e),
    (writes.weaken inside).preserves F.stable F.clean r.world, r.admits,
    writes.cells r.cells ?_ ?_,sp,inst,vec,r.retained.trans keep,df,fp⟩
  · rw [text_size]
    exact fun i hit arg => F.placed.text _ hit (inside _ arg)
  · intro i hit
    apply separate.exclude
    apply F.layout.scratch_inside.mem
    simp only [StackMap.scratch,Region.contains] at hit ⊢
    omega

theorem InFrame.writeResult (r : InFrame F st ws p y)
    (copy : Slice im p (resultBytes i)) (fit : i < size/8) (space : 0 < s.count) :
    Reaches X (fun b w => InFrame F st ws (p+12) ⟨b,w,y.f⟩ ∧
      word X w s.vector.toNat (ws i).toBitVec) 2 y.a y.v := by
  obtain ⟨_,_,_,_,frame⟩ := F.proof
  have := frame.accounts
  have := frame.bounded
  unfold resultBytes at copy
  obtain ⟨read,write⟩ := copy.split
  have get := read.matches (op := Slot.load .rax (disp i)) (by
    rw [List.map_append,Bytes.word_map (by omega),← asDisp (by omega)]
    exact Bytes.loadA _)
  have store := write.matches (op := Copy.writeResult) (by decide +kernel)
  have cells := r.1.cells
  obtain ⟨al,lo⟩ := cells.limits fit
  have bound := F.placed.args_low
  obtain ⟨val,old⟩ := r.1.backing.vector 0 space
  rw [Nat.mul_zero,Nat.add_zero] at old
  refine Slot.step cells.text cells.low get r.2 fun _ _ _ plain restart =>
    loadWord (value := (ws i).toBitVec) plain restart (by rw [r.1.rsp]; rfl)
      al lo (cells.data i fit _ (.inl rfl)) ?_
  refine Slot.step cells.text cells.low store rfl fun _ _ _ plain restart =>
    Copy.write (value := val) plain restart (by simp [IntRegs.set, Table.get_set, r.1.vectorReg])
      (F.placed.args_aligned space) (by omega) (old _ (.inr rfl)) ?_
  rw [Reaches]
  simp only [IntRegs.set,Table.get_set_self]
  have wrote : Writes X s.args.contains y.v (putBytes y.v s.vector.toNat
      (Bits.toBytes (ws i).toBitVec)) := by
    refine Writes.put cells.apart ?_
    intro j low high
    change j < s.vector.toNat + 8 at high
    exact ⟨low,by dsimp [Site.args]; omega⟩
  refine ⟨⟨r.1.output wrote ?_ ?_ ?_ ?_ r.1.df r.1.fp,rfl⟩,mapped.put old cells.apart rfl⟩
  · simp [Table.get_set,r.1.rsp]
  · simp [Table.get_set,r.1.instanceReg]
  · simp [Table.get_set,r.1.vectorReg]
  · rintro g (rfl | rfl | rfl | rfl) <;> simp [Table.get_set]

#print axioms InFrame.writeResult

end LeanExe.X86.Execution
