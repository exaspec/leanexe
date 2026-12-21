module

public import DirectX86.Departures

@[expose] public section

namespace LeanExe.X86.Native.Interval
open _root_.X86 X86.Insn X86.User X86.User.WpEnv X86.Demo Dispatch Slot

set_option maxRecDepth 12000

variable {a b c z : Builder} {im : Image} {pol : Policy}
    {i n p q l : Nat} {xs ys : List UInt8}
variable {v : View} {first count next target exit : Nat}

variable {X : Setting} {r : IntRegs} {w : MachineView} {base : Nat}
    {status : UInt32} {opcode : Instr} {err : UInt8}

theorem Relative.jumps (edge : Relative z im p [0xe9] l)
    (mark : z.labels[l]? = some (some q))
    (rip : r.rip = pc base p) (low : base + (text im).length < 2^47)
    (code : PointsTo w.kernel.space X.footprint w.mem .execute base (text im)) :
    Reaches X (fun b u => b.rip = pc base q ∧ b.gpr = r.gpr ∧
      b.flags.df = r.flags.df ∧ u = w) 1 r w := by
  have target := edge.bound mark
  refine Slot.step code low (edge.jump mark base) rip fun _ _ _ _ _ => ?_
  apply Slot.jumpTo <;> dsimp only <;> rw [BitVec.add_comm, BitVec.sub_add_cancel]
  · exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) (by omega)
  · rw [Reaches]
    exact ⟨rfl,rfl,rfl,rfl⟩

def StatusPath (im : Image) (p q : Nat) (status : UInt32) : Prop :=
  ∀ {X : Setting} {r : IntRegs} {w : MachineView} {base : Nat},
    r.rip = pc base p → base + (text im).length < 2^47 →
    PointsTo w.kernel.space X.footprint w.mem .execute base (text im) →
    Reaches X (fun b u => b.rip = pc base q ∧
      b.gpr = r.gpr.set .rax (status.toBitVec.setWidth 64) ∧
      b.flags.df = r.flags.df ∧ u = w) 2 r w

theorem setStatus (h : Seen v (raw xs) a () b) (edge : Seen v (Native.jump l) b () c)
    (mark : LabelAt v l q) (code : xs.map UInt8.toBitVec ∈ Bytes.portable opcode)
    (sets : SetsKeepingDF opcode .rax (fun _ => status.toBitVec.setWidth 64)) :
    StatusPath v.image a.code.size q status := by
  intro X r w base rip low bytes
  obtain ⟨seq,atJ⟩ := h.raw
  unfold jump at edge
  have rel := edge.rel.1
  rw [atJ] at rel
  refine Slot.step bytes low (seq.matches code) rip fun _ _ _ _ _ =>
    sets _ _ _ _ fun f df => ?_
  refine (rel.jumps mark rfl low bytes).mono ?_
  rintro b u ⟨pos,regs,direction,same⟩
  exact ⟨pos,regs,direction.trans df,same⟩

theorem Seen.zero (h : Seen v (Native.raw [0x31,0xc0]) a () b) (edge : Seen v (Native.jump l) b () c)
    (mark : LabelAt v l q) : StatusPath v.image a.code.size q 0 :=
  setStatus (status := 0) h edge mark (opcode := Copy.clear) (by decide +kernel) Copy.clearDF

theorem Seen.trap (h : Seen v (fault v.frame err) a () b)
    (known : err = 1 ∨ err = 2 ∨ err = 3) (mark : LabelAt v v.frame.exit q) :
    StatusPath v.image a.code.size q err.toUInt32 := by
  unfold fault at h
  obtain ⟨_,_,head,edge⟩ := h.split (Stays.raw_t _) (fun _ => Stays.jump_t _)
  refine setStatus head edge mark (opcode := imm .rax err.toUInt32.toBitVec) ?_ ?_
  · rcases known with rfl | rfl | rfl <;> decide +kernel
  · intro s a x Q k
    exact setImm (k _ rfl)

#print axioms Seen.zero
#print axioms Seen.trap

end LeanExe.X86.Native.Interval
