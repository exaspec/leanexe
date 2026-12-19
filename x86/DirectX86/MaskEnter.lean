module

public import DirectX86.MaskRun

/-! The fall-through case of an if. No memory from the then arm is
needed to execute the condition. -/

@[expose] public section

open X86 X86.Insn X86.User X86.User.WpEnv X86.Demo
namespace LeanExe.X86.Loop
open LeanExe.X86.Slot LeanExe.X86.Dispatch

theorem fallthrough {s : WpEnv} {a : IntRegs} {x : InstrState}
    {Q : IntRegs → Contents → Prop} {len : Nat} (no : Cond.equal.holds a.flags = false)
    (k : Q a x.mem) : s.Computes (forward len) a x Q := by
  rintro r _ rfl
  exact .bind (.done rfl (.bind (.done rfl (.bind (.done rfl
    (.when (fun yes => absurd yes (Bool.eq_false_iff.mp no)) fun _ => ⟨rfl, _, rfl, k⟩))))))

theorem take_if {n i len : Nat} {ws : Words} {bytes : List UInt8}
    (lt : i < n) (val : ws i = 1) (size : bytes.length = 16)
    (ok : skipOK (bytes.map UInt8.toBitVec) 0 i len = true) :
    Interval n ws ws bytes 3 := by
  intro X start sp a v pre post code init
  obtain ⟨rip, rsp, cells⟩ := init
  obtain ⟨al, low⟩ := cells.limits lt
  have valid : skipOK code pre.length i len = true := by
    simp only [skipOK, Bool.and_eq_true] at ok ⊢
    obtain ⟨⟨ld, check⟩, go⟩ := ok
    exact ⟨⟨matches_inside ld pre post, matches_inside check pre post⟩, matches_inside go pre post⟩
  simp only [skipOK, Bool.and_eq_true] at valid
  obtain ⟨⟨ld, check⟩, go⟩ := valid
  rw [size]
  refine Slot.step cells.text cells.low ld rip fun _ _ _ plain restarts =>
    loadWord (value := (ws i).toBitVec) plain restarts (by rw [rsp]; rfl) al low
      (cells.data i lt _ (.inl rfl)) ?_
  refine Slot.step cells.text cells.low check rfl fun _ _ _ _ _ => zero fun f flag => ?_
  have no : Cond.equal.holds f = false := by
    change f.zf = false
    rw [flag]
    simp only [IntRegs.set, Table.get_set_self, val]
    rfl
  refine Slot.step cells.text cells.low go rfl fun _ _ _ _ _ => fallthrough no ?_
  rw [Reaches]
  refine ⟨⟨rfl, ?_, cells⟩, ?_, .refl⟩
  · simp [IntRegs.set, Table.get_set, rsp]
  · intro g ne _
    simp [IntRegs.set, Table.get_set, ne]

def maskPrefix := maskBytes ++ ifBytes

theorem marked {n : Nat} (ws : Words) (room : 15 ≤ n)
    (setBit : bit (ws 7) (ws 9) ≠ 0) :
    Interval n ws (masked ws) maskPrefix 25 := by
  refine (mask_run ws room).append (take_if (i := 13) (len := 933) (by omega) ?_ rfl
    (by decide +kernel))
  rw [mask_value, neq, ite_eq_right setBit]
  rfl

def jumpZero : List UInt8 := [0xe9,0,0,0,0]

theorem zero_jump {n : Nat} (ws : Words) : Interval n ws ws jumpZero 1 := by
  intro X start sp r v pre post code init
  obtain ⟨rip, rsp, cells⟩ := init
  have ok : matchesOp (jumpZero.map UInt8.toBitVec) 0 5 (goto 0) = true := by decide +kernel
  have enc := matches_inside ok pre post
  have low : (pc start (pre.length+5) + 0#64).toNat < 2^47 := by
    rw [BitVec.add_zero]
    have fits := cells.low
    simp only [code, List.length_append, List.length_map, show jumpZero.length = 5 from rfl] at fits
    exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) (by omega)
  refine Slot.step cells.text cells.low enc rip fun _ _ _ _ _ => jumpTo low ?_
  rw [Reaches]
  exact ⟨⟨BitVec.add_zero _, rsp, cells⟩, fun _ _ _ => rfl, .refl⟩

#print axioms fallthrough
#print axioms take_if
#print axioms marked
#print axioms zero_jump

end LeanExe.X86.Loop
