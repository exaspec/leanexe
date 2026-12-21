module

public import DirectX86.SseExact

@[expose] public section

namespace LeanExe.X86.Execution.SSE
open _root_.X86 _root_.X86.Insn _root_.X86.Demo

set_option maxRecDepth 12000

variable {w : Bool} {x y : Value w} {m n r : Nat} {s : Bool}

def product (x y : Value w) :=
  if nan x || nan y then (nanWord w).toBitVec
  else
    let sign := negative x != negative y
    if infinite x then
      if magnitude y == 0 then (nanWord w).toBitVec else packed w sign (infinityCode w)
    else if infinite y then
      if magnitude x == 0 then (nanWord w).toBitVec else packed w sign (infinityCode w)
    else if magnitude x == 0 || magnitude y == 0 then packed w sign 0
    else ratio w sign (magnitude x * magnitude y) (2 ^ scale w)

theorem zero_product (w s : Bool) (a b : Nat) :
    ratio w s (a*b) (2^scale w) =
      if a == 0 || b == 0 then packed w s 0 else ratio w s (a*b) (2^scale w) := by
  split
  · rename_i h
    have z : a*b = 0 := by simpa using h
    rw [z,ratio_zero _ _ (Nat.two_pow_pos _)]
  · rfl

theorem result_mul (x y : Value w) : result .mul x y = product x y := by
  rw [result_eq]
  unfold product
  split
  · rfl
  · rename_i good
    obtain ⟨hl,hr⟩ := Bool.or_eq_false_iff.mp (Bool.eq_false_iff.mpr good)
    cases ax : infinite x <;> cases ay : infinite y
    · rw [finite_value hl ax,finite_value hr ay,exactOp,Ieee.mul,number_ratio]
      exact zero_product w _ _ _
    · rw [finite_value hl ax,inf_value ay,exactOp,Ieee.mul]
      cases hx : magnitude x == 0
      · have comm (a b : Bool) : (a != b) = (b != a) := by cases a <;> cases b <;> rfl
        rw [comm (negative y)]
        exact number_inf w _
      · exact number_invalid w
    · rw [inf_value ax,finite_value hr ay,exactOp,Ieee.mul]
      cases hy : magnitude y == 0
      · exact number_inf w _
      · exact number_invalid w
    · rw [inf_value ax,inf_value ay,exactOp,Ieee.mul,number_inf,infinity_magnitude ay]
      simp [(ceiling_pos w).ne']

def quotient (x y : Value w) :=
  if nan x || nan y then (nanWord w).toBitVec
  else
    let sign := negative x != negative y
    if infinite x then
      if infinite y then (nanWord w).toBitVec else packed w sign (infinityCode w)
    else if infinite y then packed w sign 0
    else if magnitude y == 0 then
      if magnitude x == 0 then (nanWord w).toBitVec else packed w sign (infinityCode w)
    else if magnitude x == 0 then packed w sign 0
    else ratio w sign (magnitude x * 2 ^ scale w) (magnitude y)

theorem result_div (x y : Value w) : result .div x y = quotient x y := by
  rw [result_eq]
  unfold quotient
  split
  · rfl
  · rename_i good
    obtain ⟨hl,hr⟩ := Bool.or_eq_false_iff.mp (Bool.eq_false_iff.mpr good)
    cases ax : infinite x <;> cases ay : infinite y
    · rw [finite_value hl ax,finite_value hr ay,exactOp,Ieee.div]
      by_cases hy : magnitude y = 0
      · by_cases hx : magnitude x = 0 <;> simp [hy,hx,number_div0,number_invalid]
      · by_cases hx : magnitude x = 0
        · simp [hx,hy,number_ratio,ratio_zero _ _ (Nat.pos_of_ne_zero hy)]
        · simp [hx,hy,number_ratio,Ieee.one,scale,power,precision]
    · rw [finite_value hl ax,inf_value ay,exactOp,Ieee.div,number_ratio,ratio_zero _ _ (by decide)]
      rfl
    · rw [inf_value ax,finite_value hr ay,exactOp,Ieee.div,number_inf]
      rfl
    · rw [inf_value ax,inf_value ay]
      exact number_invalid w

#print axioms result_mul
#print axioms result_div

end LeanExe.X86.Execution.SSE
