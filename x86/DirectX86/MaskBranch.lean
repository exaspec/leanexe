module

public import DirectX86.MaskCalc

/-! Wasm if with an empty else branch. A zero condition skips the entire
then arm. Its bytes are arbitrary, including any nested jumps. -/

@[expose] public section

open X86 X86.Insn X86.User X86.User.WpEnv X86.Demo
namespace LeanExe.X86.Loop
open LeanExe.X86.Slot LeanExe.X86.Dispatch

def forward (len : Nat) : Instr := .branch (.jcc .equal .b64 (BitVec.ofNat 64 len))

def skipOK (code : List Byte) (pos i len : Nat) : Bool :=
  matchesOp code pos 8 (load .rax (disp i)) &&
  matchesOp code (pos+8) 2 test &&
  matchesOp code (pos+10) 6 (forward len)

theorem skip_if {n i : Nat} {ws : Words} {bytes arm : List UInt8}
    (lt : i < n) (val : ws i = 0) (size : bytes.length = 16)
    (ok : skipOK (bytes.map UInt8.toBitVec) 0 i arm.length = true) :
    Interval n ws ws (bytes ++ arm) 3 := by
  intro X start sp a v pre post code init
  obtain ⟨rip, rsp, cells⟩ := init
  obtain ⟨al, low⟩ := cells.limits lt
  have valid : skipOK code pre.length i arm.length = true := by
    simp only [skipOK, Bool.and_eq_true, code, List.map_append, List.append_assoc] at ok ⊢
    obtain ⟨⟨ld, check⟩, go⟩ := ok
    exact ⟨⟨matches_inside ld pre _, matches_inside check pre _⟩, matches_inside go pre _⟩
  simp only [skipOK, Bool.and_eq_true] at valid
  obtain ⟨⟨ld, check⟩, go⟩ := valid
  have target : pc start (pre.length+16) + BitVec.ofNat 64 arm.length =
      pc start (pre.length+(bytes ++ arm).length) := by
    unfold pc Bits.ofNat
    rw [← BitVec.ofNat_add, List.length_append, size, Nat.add_assoc, Nat.add_assoc]
  have dest : (pc start (pre.length+16) + BitVec.ofNat 64 arm.length).toNat < 2^47 := by
    have bound := cells.low
    simp only [code, List.length_append, List.length_map] at bound
    rw [target, List.length_append]
    exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) (by omega)
  refine Slot.step cells.text cells.low ld rip fun _ _ _ plain restarts =>
    loadWord (value := (ws i).toBitVec) plain restarts (by rw [rsp]; rfl) al low
      (cells.data i lt _ (.inl rfl)) ?_
  refine Slot.step cells.text cells.low check rfl fun _ _ _ _ _ => zero fun f flag => ?_
  have yes : Cond.equal.holds f = true := by
    change f.zf = true
    rw [flag]
    simp only [IntRegs.set, Table.get_set_self, val]
    rfl
  refine Slot.step cells.text cells.low go rfl fun _ _ _ _ _ =>
    .jcc dest (fun _ => ?_) (fun no => by simp [yes] at no)
  rw [Reaches]
  refine ⟨⟨target, ?_, cells⟩, ?_, .refl⟩
  · simp [IntRegs.set, Table.get_set, rsp]
  · intro g ne _
    simp [IntRegs.set, Table.get_set, ne]

#print axioms skip_if

end LeanExe.X86.Loop
