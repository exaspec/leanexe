module

public import DirectX86.CallSite

/-! Check the actual 16-byte sequence that passes the instance and a
frame-relative argument vector to a directly called function. -/

@[expose] public section

open X86 X86.Insn X86.User X86.User.WpEnv X86.Demo
namespace LeanExe.X86.Link
open LeanExe.X86.Slot LeanExe.X86.Dispatch

def loadVector (slot : Nat) : Instr :=
  .move (.lea .b64 .rsi ⟨.ss, .regs (some .rsp) none, disp slot, .b64⟩)

theorem vectorAddress (slot : Nat) :
    Sets (loadVector slot) .rsi (fun g => addr (g.get .rsp) slot) := by
  rintro s a x Q k r o rfl
  refine .bind (.done rfl (.bind (.done (a := addr (r.gpr.get .rsp) slot) (r' := r) ?_ ?_)))
  · change (.ret (Bits.zext 64 (r.gpr.get .rsp + 0#64 + disp slot), r) : Prog _) = _
    simp [Bits.zext, addr]
  · exact ⟨rfl, _, rfl, k _⟩

def displacement (atByte target : Nat) : U64 :=
  Bits.ofNat 64 target - Bits.ofNat 64 (atByte + 16)

def checkSite (bytes : List Byte) (atByte target slot : Nat) : Bool :=
  bytes.length == 16 &&
    matchesOp bytes 0 3 (mov .rdi .r12) &&
    matchesOp bytes 3 8 (loadVector slot) &&
    encodePortably (Encode.baseline .long64 [])
      (.branch (.call .b64 (displacement atByte target))) == some (bytes.drop 11)

theorem relocation (base atByte target : Nat) :
    pc (base+atByte+11) 5 + displacement atByte target = pc (base+target) 0 := by
  unfold pc displacement Bits.ofNat
  rw [show base + atByte + 11 + 5 = base + (atByte + 16) by omega,
    Nat.add_zero (base + target), BitVec.ofNat_add, BitVec.ofNat_add (n := 64) base target]
  rw [BitVec.add_assoc, BitVec.add_comm _ (BitVec.ofNat 64 target - _), BitVec.sub_add_cancel]

theorem setup {X : Setting} {a : IntRegs} {v : MachineView} {bytes : List Byte}
    {base atByte target slot : Nat}
    (ok : checkSite bytes atByte target slot = true)
    (rip : a.rip = pc (base+atByte) 0)
    (low : base+atByte+16 < 2^47)
    (held : PointsTo v.kernel.space X.footprint v.mem .execute (base+atByte) bytes) :
    Reaches X (fun b w => w = v ∧
      b.gpr = (a.gpr.set .rdi (a.gpr.get .r12)).set .rsi (addr (a.gpr.get .rsp) slot) ∧
      DirectCall X b w (base+atByte+11) (base+target) (displacement atByte target)
        (bytes.drop 11)) 2 a v := by
  simp only [checkSite, Bool.and_eq_true, beq_iff_eq] at ok
  obtain ⟨⟨⟨len, move⟩, lea⟩, call⟩ := ok
  have room : base+atByte + bytes.length < 2^47 := by omega
  refine Slot.step held room move rip fun _ _ _ _ _ => Sets.mov _ _ _ _ fun _ => ?_
  refine Slot.step held room lea rfl fun _ _ _ _ _ => vectorAddress slot _ _ _ _ fun _ => ?_
  rw [Reaches]
  refine ⟨rfl, rfl, rfl, ⟨?_, ?_⟩, held.drop 11, ?_, relocation ..⟩
  · rw [List.length_drop]; omega
  · rw [List.drop_zero, List.take_of_length_le (by rw [List.length_drop]; omega)]
    exact call
  · rw [List.length_drop]; omega

#print axioms setup

end LeanExe.X86.Link
