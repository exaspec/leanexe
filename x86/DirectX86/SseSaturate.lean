module

public import DirectX86.SseThreshold
public import DirectX86.SseSource

@[expose] public section

namespace LeanExe.X86.Execution.SSE
open _root_.X86 _root_.X86.Insn _root_.X86.Demo

set_option maxRecDepth 12000

variable {w : Bool} {x y : Value w} {m n r : Nat} {s : Bool}

def signedLimit (a : Int) : UInt32 :=
  if a ≤ -((2 : Int)^31) then 0x80000000
  else if (2 : Int)^31-1 ≤ a then 0x7fffffff
  else Wasm.IEEE32.intToUInt32 a

def signedSource (x : Value false) : UInt32 :=
  if nan x then 0
  else match truncInt x with
    | none => if negative x then 0x80000000 else 0x7fffffff
    | some a => signedLimit a

theorem negative_limit (m : Nat) :
    (signedLimit (-(m : Int))).toBitVec =
      if 2^31 < m then 0x80000000#32 else 0#32 - BitVec.ofNat 32 m := by
  apply BitVec.eq_of_toNat_eq
  simp [signedLimit,Wasm.IEEE32.intToUInt32,apply_ite UInt32.toBitVec,
    apply_ite BitVec.toNat]
  repeat' first | rfl | omega | split

theorem positive_limit (m : Nat) :
    (signedLimit m).toBitVec =
      if 2^31 ≤ m then 0x7fffffff#32 else BitVec.ofNat 32 m := by
  apply BitVec.eq_of_toNat_eq
  simp [signedLimit,Wasm.IEEE32.intToUInt32,apply_ite UInt32.toBitVec,
    apply_ite BitVec.toNat]
  repeat' first | rfl | omega | split

def clamp (x : Value false) :=
  if nan x then 0#32
  else if (threshold false 31 : Int) ≤ scaled x then 0x7fffffff#32
  else toSigned false false x

theorem clamp_eq (x : Value false) : clamp x = (signedSource x).toBitVec := by
  unfold clamp signedSource
  cases hn : nan x
  · simp only [Bool.false_eq_true,↓reduceIte]
    cases hi : infinite x
    · rw [trunc_finite hn hi,finite_trunc _ (finite_value hn hi),scaled]
      cases s : negative x
      · have limit : (threshold false 31 : Int) ≤ signed false (magnitude x) ↔ 2^31 ≤ whole x := by
          simp only [threshold,signed,Bool.false_eq_true,↓reduceIte,Int.ofNat_le,whole]
          exact (Nat.le_div_iff_mul_le (positive false)).symm
        simp only [limit]
        change (if 2^31 ≤ whole x then 0x7fffffff#32 else if 2^31-1 < whole x then 0x80000000#32 else BitVec.ofNat 32 (whole x)) =
          (signedLimit (whole x)).toBitVec
        rw [positive_limit]
        split <;> first | rfl | rw [ite_eq_right (by omega)]
      · have pos : 0 < threshold false 31 := Nat.mul_pos (Nat.two_pow_pos _) (positive _)
        have h : ¬ (threshold false 31 : Int) ≤ signed true (magnitude x) := by
          simp [signed]; omega
        simp only [h,↓reduceIte]
        exact (negative_limit (whole x)).symm
    · rw [trunc_inf hi,inf_trunc _ (inf_value hi),scaled,infinity_magnitude hi]
      have lim := limit31.2
      cases negative x <;> simp only [signed,Bool.false_eq_true,↓reduceIte]
      · exact ite_eq_left (by omega : (threshold false 31 : Int) ≤ ceiling false)
      · exact ite_eq_right (by omega : ¬ (threshold false 31 : Int) ≤ -(ceiling false : Int))
  · rfl

theorem clamp32 (x : UInt32) :
    Bits.zext 64 (clamp x.toBitVec) = (Wasm.i32TruncSatF32S x).toUInt64.toBitVec := by
  erw [clamp_eq]
  exact (operand_repr false (signedSource x.toBitVec)).symm

#print axioms clamp32

end LeanExe.X86.Execution.SSE
