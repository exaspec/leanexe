module

public import DirectX86.FillSlot

/-! Frame-preserving execution rules with arbitrary surrounding code.
The postcondition is the same invariant at the next instruction. -/

@[expose] public section

open X86 X86.User X86.Demo
namespace LeanExe.X86.Slot
open LeanExe.X86.Dispatch

def Interval (n : Nat) (ws us : Words) (code : List UInt8) (steps : Nat) : Prop :=
  ∀ (X : Setting) (start : Nat) (sp : U64) (a : IntRegs) (v : MachineView)
    (pre post : List Byte),
    let body := pre ++ (code.map UInt8.toBitVec ++ post)
    At X start body sp n ws pre.length a v →
    Reaches X (fun b w => At X start body sp n us (pre.length + code.length) b w ∧
      Keeps a b ∧ Outside X sp n v w) steps a v

variable {n i steps count : Nat} {ws us vs : Words} {one two : List UInt8}

theorem Interval.append (h : Interval n ws us one steps) (g : Interval n us vs two count) :
    Interval n ws vs (one ++ two) (steps + count) := by
  intro X start sp a v pre post body init
  simp only [body, List.map_append, List.append_assoc] at init ⊢
  rw [Nat.add_comm steps count]
  refine (h X start sp a v pre (two.map UInt8.toBitVec ++ post) init).bind fun b w after => ?_
  have next := g X start sp b w (pre ++ one.map UInt8.toBitVec) post
  simp only [List.append_assoc, List.length_append, List.length_map, Nat.add_assoc] at next ⊢
  refine (next after.1).mono fun _ _ result => ?_
  exact ⟨result.1, after.2.1.trans result.2.1, after.2.2.trans result.2.2⟩

theorem Interval.of_computes {out : UInt64}
    (h : Computes i (one.map UInt8.toBitVec) (ws i) (ws (i+1)) out) (room : i+1 < n) :
    Interval n ws (put ws i out) one 4 := by
  intro X start sp a v pre post body init
  obtain ⟨rip, rsp, cells⟩ := init
  have lt : i < n := by omega
  have adj : (addr sp (i+1)).toNat = (addr sp i).toNat + 8 := by
    rw [cells.address lt, cells.address room]
    omega
  have code := cells.text.drop pre.length
  unfold body at code
  rw [List.drop_left] at code
  have low := cells.low
  simp only [body, List.length_append, List.length_map] at low
  have run := h X v a (start + pre.length)
  dsimp only at run
  rw [rsp] at run
  have out := run rip (by rw [List.length_map]; omega) code.left
    (cells.limits lt).1 adj (cells.limits room).2
    (cells.data i lt _ (.inl rfl)) (cells.data i lt _ (.inr rfl))
    (cells.data (i+1) room _ (.inl rfl))
  refine out.mono fun b w done => ?_
  obtain ⟨pc', regs, mem⟩ := done
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · rw [pc']
    simp only [pc, List.length_map, Nat.add_assoc]
  · simp [regs, Table.get_set, rsp]
  · rw [mem]
    exact cells.update lt _
  · intro g left right
    simp [regs, Table.get_set, left, right]
  · rw [mem]
    exact cells.outside lt _

theorem Interval.binary {op : BinOp} (h : Implements op i one) (room : i+1 < n) :
    Interval n ws (put ws i (result op (ws i) (ws (i+1)))) one 4 := by
  exact Interval.of_computes (h.computes _ _) room

theorem matches_inside {bytes : List Byte} {off len : Nat} {instr : Instr}
    (h : matchesOp bytes off len instr = true) (pre post : List Byte) :
    matchesOp (pre ++ (bytes ++ post)) (pre.length+off) len instr = true := by
  simp only [matchesOp, Bool.and_eq_true, decide_eq_true_eq, List.length_append] at h ⊢
  refine ⟨by omega, ?_⟩
  rw [List.drop_length_add_append]
  rw [List.drop_append_of_le_length (by omega),
    List.take_append_of_le_length (by rw [List.length_drop]; omega)]
  exact h.2

theorem Interval.fill {arg : Input}
    (valid : arg.valid n) (lt : i < n)
    (ok : checkFill (one.map UInt8.toBitVec) 0 i arg = true)
    (size : one.length = arg.width + 8) :
    Interval n ws (put ws i (arg.value ws)) one 2 := by
  intro X start sp a v pre post body init
  rw [size, ← Nat.add_assoc]
  refine Slot.fillFramed init valid lt ?_
  simp only [checkFill, Bool.and_eq_true] at ok ⊢
  exact ⟨matches_inside ok.1 pre post, by simpa using matches_inside ok.2 pre post⟩

#print axioms Interval.append
#print axioms Interval.of_computes
#print axioms Interval.binary
#print axioms Interval.fill

end LeanExe.X86.Slot
