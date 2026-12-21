module

public import DirectX86.SseUnsignedLimit

@[expose] public section

namespace LeanExe.X86.Execution.SSE
open _root_.X86 _root_.X86.Insn _root_.X86.Demo

set_option maxRecDepth 12000

variable {w : Bool} {x y : Value w} {m n r : Nat} {s : Bool}

theorem restore_bit (lo : 2^63 ≤ n) (hi : n < 2^64) :
    (Bits.ofNat 64 (n-2^63)).setBit 63 true = (UInt64.ofNat n).toBitVec := by
  apply BitVec.eq_of_toNat_eq
  have eq := signBit_nat (n := 63) (Bits.ofNat 64 (n-2^63)) true
  unfold Bits.toNat at eq
  rw [eq]
  simp [Bits.ofNat]
  omega

theorem twice_limit (w : Bool) : threshold w 64 = threshold w 63 + threshold w 63 := by
  unfold threshold
  rw [← Nat.add_mul]
  rfl

theorem upper_part (hx : decode w x = .finite false (magnitude x))
    (lo : threshold w 63 ≤ magnitude x) (hi : magnitude x < threshold w 64) :
    ((toSigned w true (computed .sub x (point w (limitWord w false)))).zext 64).setBit 63 true =
      (UInt64.ofNat (whole x)).toBitVec := by
  have a : 2^63 ≤ whole x := (Nat.le_div_iff_mul_le (positive w)).mpr lo
  have b : whole x < 2^64 := (Nat.div_lt_iff_lt_mul (positive w)).mpr hi
  have room : magnitude x - threshold w 63 < threshold w 63 := by
    rw [twice_limit] at hi
    omega
  have shift : (magnitude x - threshold w 63) / unit w = whole x - 2^63 := by
    rw [threshold,Nat.mul_comm,Nat.sub_mul_div]; rfl
  rw [trunc_pos true (sub_offset hx lo hi) room,shift]
  have same (v : Bits 64) : v.zext 64 = v := BitVec.setWidth_eq _
  erw [same]
  exact restore_bit a b

theorem lower_part (hx : decode w x = .finite false (magnitude x))
    (lo : magnitude x < threshold w 63) :
    (toSigned w true x).zext 64 = (UInt64.ofNat (whole x)).toBitVec := by
  rw [trunc_pos true hx lo]
  exact BitVec.setWidth_eq _

#print axioms upper_part
#print axioms lower_part

end LeanExe.X86.Execution.SSE
