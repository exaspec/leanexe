module

public import DirectX86.LoopBranch

/-! A back edge from an increment to the start of a counted loop.
The displacement is checked relative to the end of the jump. -/

@[expose] public section

open X86 X86.Insn X86.User X86.User.WpEnv X86.Demo
namespace LeanExe.X86.Slot
open LeanExe.X86.Dispatch

def goto (d : U64) : Instr := .branch (.jmp .b64 d)

theorem jumpTo {s : WpEnv} {a : IntRegs} {x : InstrState} {Q : IntRegs → Contents → Prop}
    {d : U64} (low : (a.rip + d).toNat < 2^47)
    (k : Q { a with rip := a.rip + d } x.mem) :
    s.Computes (goto d) a x Q := by
  rintro r o rfl
  refine .bind (.done rfl (.bind (.done rfl ?_)))
  exact .jump (target := r.rip + d) o low ⟨rfl, _, rfl, k⟩

def ReturnsTo (n : Nat) (ws us : Words) (bytes : List UInt8) (steps gap : Nat) : Prop :=
  ∀ (X : Setting) (start : Nat) (sp : U64) (r : IntRegs) (v : MachineView)
    (pre post : List Byte),
    let code := pre ++ (bytes.map UInt8.toBitVec ++ post)
    gap ≤ pre.length →
    At X start code sp n ws pre.length r v →
    Reaches X (fun b w => At X start code sp n us (pre.length-gap) b w ∧
      Keeps r b ∧ Outside X sp n v w) steps r v

theorem back_dest (start pos gap len : Nat) (inside : gap ≤ pos) :
    pc start (pos+len+5) + -(BitVec.ofNat 64 (gap+len+5)) = pc start (pos-gap) := by
  unfold pc Bits.ofNat
  rw [show start + (pos+len+5) = start + (pos-gap) + (gap+len+5) by omega,
    BitVec.ofNat_add, ← BitVec.sub_eq_add_neg, BitVec.add_sub_cancel]

theorem Interval.jump {n steps gap : Nat} {ws us : Words} {bytes jmp : List UInt8}
    (h : Interval n ws us bytes steps)
    (ok : matchesOp (jmp.map UInt8.toBitVec) 0 5 (goto (-(BitVec.ofNat 64 (gap+bytes.length+5)))) = true) :
    ReturnsTo n ws us (bytes ++ jmp) (steps+1) gap := by
  intro X start sp r v pre post code inside init
  simp only [code, List.map_append, List.append_assoc] at init ⊢
  rw [Nat.add_comm steps 1]
  refine (h X start sp r v pre (jmp.map UInt8.toBitVec ++ post) init).bind ?_
  rintro b w ⟨⟨rip, rsp, cells⟩, kept, outside⟩
  have enc := matches_inside ok (pre ++ bytes.map UInt8.toBitVec) post
  simp only [List.append_assoc, List.length_append, List.length_map, Nat.add_zero] at enc
  have eq := back_dest start pre.length gap bytes.length inside
  have low : (pc start (pre.length+bytes.length+5) +
      -(BitVec.ofNat 64 (gap+bytes.length+5))).toNat < 2^47 := by
    rw [eq]
    have room := cells.low
    simp only [List.length_append] at room
    exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) (by omega)
  refine Slot.step cells.text cells.low enc rip fun _ _ _ _ _ => jumpTo low ?_
  rw [Reaches]
  exact ⟨⟨eq, rsp, cells⟩, kept, outside⟩

#print axioms Interval.jump

end LeanExe.X86.Slot
