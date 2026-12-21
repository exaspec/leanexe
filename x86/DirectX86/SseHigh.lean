module

public import DirectX86.SseHalf
public import DirectX86.SseNormal

@[expose] public section

namespace LeanExe.X86.Execution.SSE
open _root_.X86 _root_.X86.Insn _root_.X86.Demo

set_option maxRecDepth 12000

variable {w : Bool} {x y : Value w} {m n r : Nat} {s : Bool}

def dropBits (w : Bool) := 62 - precision w

def highShift (w : Bool) := dropBits w + scale w

def highUnits (w : Bool) (m : Nat) := round m (2 ^ dropBits w) * 2 ^ highShift w

theorem shift_bound (w : Bool) : highShift w + 3 < top w := by cases w <;> decide

theorem high_scaled (w : Bool) (n : Nat) (enough : precision w ≤ n)
    (lo : 2^n ≤ m) (hi : m < 2^(n+1)) :
    shift w (m * 2^scale w) = (n - precision w) + scale w := by
  have pos := Nat.mul_pos (Nat.lt_of_lt_of_le (Nat.two_pow_pos n) lo) (Nat.two_pow_pos (scale w))
  have h : (m * 2^scale w).log2 = n + scale w := by
    rw [Nat.log2_eq_iff pos.ne']
    rw [Nat.pow_add 2 n (scale w),show n+scale w+1 = n+1+scale w by omega,
      Nat.pow_add 2 (n+1) (scale w)]
    exact ⟨Nat.mul_le_mul_right _ lo, Nat.mul_lt_mul_of_pos_right hi (Nat.two_pow_pos _)⟩
  rw [shift,h]
  omega

theorem rounded_int (w : Bool) (m k : Nat) :
    round (m * 2^scale w) (2^(k + scale w)) = round m (2^k) := by
  rw [Nat.pow_add 2 k (scale w),scale_round _ _ (Nat.two_pow_pos _)]

theorem half_decoded (w : Bool) (lo : 2^62 ≤ m) (hi : m < 2^63) :
    decode w (fromSigned w m) = .finite false (highUnits w m) := by
  have h : shift w (m * 2^scale w) = highShift w :=
    high_scaled w 62 (by cases w <;> decide) lo hi
  obtain ⟨a,b⟩ := quotient_bounds w (m * 2^scale w) 1
  simp only [Nat.div_one,Nat.one_mul,h,highShift,rounded_int] at a b
  refine decode_assembled _ (k := highShift w) (by have := shift_bound w; omega)
    (a (by cases w <;> decide)) b ?_
  rw [bits,natural,ratio_int,h,highShift,rounded_int]

theorem half_same (w : Bool) (n : Nat) :
    round (halfOdd n) (2^dropBits w) = round n (2^(dropBits w+1)) := by
  have eq : 2^dropBits w = 4 * 2^(dropBits w-2) := by
    change 2^dropBits w = 2^2 * 2^(dropBits w-2)
    rw [← Nat.pow_add,show 2 + (dropBits w-2) = dropBits w by cases w <;> decide]
  rw [Nat.pow_succ',eq,← Nat.mul_assoc,half_round]

theorem wide_recode (w : Bool) (lo : 2^63 ≤ n) (hi : n < 2^64) :
    ratio w false (highUnits w (halfOdd n) + highUnits w (halfOdd n)) 1 =
      (fromSigned w n).zext 64 := by
  have h : shift w (n * 2^scale w) = (dropBits w+1)+scale w := by
    rw [high_scaled w 63 (by cases w <;> decide) lo hi]
    cases w <;> rfl
  have eq := recode w false (n * 2^scale w) 1
  simp only [Nat.div_one,h,Nat.one_mul,rounded_int] at eq
  rw [natural,← eq,highUnits,half_same,show dropBits w + 1 + scale w = highShift w + 1 by
    unfold highShift; omega,Nat.pow_succ 2 (highShift w),← Nat.mul_assoc,Nat.mul_two]

#print axioms half_decoded
#print axioms wide_recode

end LeanExe.X86.Execution.SSE
