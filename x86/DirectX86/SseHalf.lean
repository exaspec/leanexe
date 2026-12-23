module

public import DirectX86.SseIntegral

@[expose] public section

namespace LeanExe.X86.Execution.SSE
open _root_.X86 _root_.X86.Insn _root_.X86.Demo

set_option maxRecDepth 12000

variable {w : Bool} {x y : Value w} {m n r : Nat} {s : Bool}

def halfOdd (n : Nat) := 2 * (n / 4) + if n % 4 == 0 then 0 else 1

theorem half_limit (lo : 2^63 ≤ n) (hi : n < 2^64) :
    2^62 ≤ halfOdd n ∧ halfOdd n < 2^63 := by
  simp only [halfOdd]
  split <;> omega

theorem half_div (n : Nat) : halfOdd n / 2 = n / 4 := by
  unfold halfOdd
  split <;> omega

theorem half_round (n d : Nat) : round (halfOdd n) (4*d) = round n (8*d) := by
  have eq : halfOdd n / (4*d) = n / (8*d) := by
    rw [← Nat.div_div_eq_div_mul,← Nat.div_div_eq_div_mul n]
    have h := half_div n
    rw [show halfOdd n / 4 = n / 8 by omega]
  have a := Nat.mod_add_div (halfOdd n) (4*d)
  have b := Nat.mod_add_div n (8*d)
  rw [eq,Nat.mul_assoc] at a
  rw [Nat.mul_assoc] at b
  have ⟨less,same⟩ : (4*d < 2*(halfOdd n % (4*d)) ↔ 8*d < 2*(n % (8*d))) ∧
      (4*d = 2*(halfOdd n % (4*d)) ↔ 8*d = 2*(n % (8*d))) := by
    have h : halfOdd n = 2*(n/4) + if n%4 = 0 then 0 else 1 := by simp [halfOdd]
    split at h <;> omega
  simp only [round,Ieee.roundDiv,eq,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq,ltb_iff,
    less,same]

theorem scale_round (n d : Nat) (pos : 0 < m) :
    round (n*m) (d*m) = round n d := by
  simp only [round,Ieee.roundDiv,Nat.mul_div_mul_right _ _ pos,Nat.mul_mod_mul_right,
    Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq,ltb_iff,← Nat.mul_assoc,
    Nat.mul_lt_mul_right pos,Nat.mul_left_inj pos.ne']

#print axioms half_round
#print axioms scale_round

end LeanExe.X86.Execution.SSE
