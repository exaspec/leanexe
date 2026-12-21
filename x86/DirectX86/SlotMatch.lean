module

public import DirectX86.NearMatch
public import DirectX86.Displaced
public import DirectX86.ChoiceRange

@[expose] public section

namespace LeanExe.X86.Native.Interval
open _root_.X86 X86.Insn X86.Encode X86.Decode X86.Demo Dispatch Slot

set_option maxRecDepth 12000

variable {a b c z : Builder} {im : Image} {pol : Policy}
    {i n p q l : Nat} {xs ys : List UInt8}
variable {v : View} {src dst : Nat} {op : Bits 64 → Instr}

theorem asDispOfLt (bound : 8*i < 2^31) :
    Bits.sext 64 (BitVec.ofNat 32 (8*i)) = disp i := by
  unfold disp Bits.ofNat Bits.sext BitVec.signExtend
  have value : (BitVec.ofNat 32 (8*i)).toInt = ((8*i : Nat) : Int) := by
    simp only [BitVec.toInt, BitVec.toNat_ofNat]
    split <;> omega
  rw [value, BitVec.ofInt_natCast]

theorem asDisp (bound : 8*(i+1) < 2^31) :
    Bits.sext 64 (BitVec.ofNat 32 (8*i)) = disp i :=
  asDispOfLt (by omega)

theorem Seen.fixed
    (h : Seen v (do Native.raw (xs ++ (← Native.slot i))) a () b)
    (enc : ∀ x : Bits 32, xs.map UInt8.toBitVec ++ x.toBytes ∈ Bytes.portable (op (x.sext 64))) :
    i < v.slots ∧ matchesOp (text v.image) a.code.size (xs.length+4) (op (disp i)) = true ∧
    b.code.size = a.code.size + (xs.length+4) := by
  obtain ⟨_,_,slot,chunk⟩ := h.split (Stays.slot_t _) (fun _ => Stays.raw_t _)
  obtain ⟨rfl,small,lt,pos⟩ := slot.slot
  obtain ⟨bytes,stop⟩ := chunk.raw
  rw [pos] at bytes stop
  rw [List.length_append] at stop
  refine ⟨lt, ?_, stop⟩
  have ok := bytes.matches (op := op (disp i)) (by
    rw [List.map_append, Bytes.word_map (by omega), ← asDisp small]
    exact enc _)
  rw [List.length_append] at ok
  exact ok

theorem Seen.loadA (h : Seen v (Native.loadA i) a () b) :
    i < v.slots ∧ matchesOp (text v.image) a.code.size 8 (Slot.load .rax (disp i)) = true ∧
    b.code.size = a.code.size + 8 :=
  h.fixed (op := Slot.load .rax) Bytes.loadA

theorem Seen.loadC (h : Seen v (Native.loadC i) a () b) :
    i < v.slots ∧ matchesOp (text v.image) a.code.size 8 (Slot.load .rcx (disp i)) = true ∧
    b.code.size = a.code.size + 8 :=
  h.fixed (op := Slot.load .rcx) Bytes.loadC

theorem Seen.saveA (h : Seen v (Native.saveA i) a () b) :
    i < v.slots ∧ matchesOp (text v.image) a.code.size 8 (Slot.store (disp i)) = true ∧
    b.code.size = a.code.size + 8 :=
  h.fixed (op := Slot.store) Bytes.saveA

#print axioms Seen.fixed
#print axioms Seen.loadA

end LeanExe.X86.Native.Interval
