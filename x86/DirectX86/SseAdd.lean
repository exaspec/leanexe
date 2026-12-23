module

public import DirectX86.SseExact

@[expose] public section

namespace LeanExe.X86.Execution.SSE
open _root_.X86 _root_.X86.Insn _root_.X86.Demo

set_option maxRecDepth 12000

variable {w : Bool} {x y : Value w} {m n r : Nat} {s : Bool}

theorem exact_add (s t : Bool) (m n : Nat) :
    let z := signed s m + signed t n
    Ieee.add .nearest (.finite s m) (.finite t n) =
      .ratio (if z == 0 then s && t else decide (z < 0)) z.natAbs 1 := by
  dsimp only
  cases s <;> cases t <;> simp [Ieee.add,Ieee.away,signed]
  all_goals
    repeat' first | omega | split
  all_goals
    congr 1 <;> first | omega | apply Bool.eq_iff_iff.mpr; simp; omega

theorem sum_round (w s : Bool) (z : Int) :
    ratio w (if z == 0 then s else decide (z < 0)) z.natAbs 1 =
      if z == 0 then packed w s 0 else ratio w (z < 0) z.natAbs 1 := by
  by_cases h : z = 0
  · subst z
    simpa using ratio_zero w s (n := 1) (by decide)
  · simp [h]

def plus (x y : Value w) : Bits 64 :=
  if nan x || nan y then (nanWord w).toBitVec
  else if infinite x then
    if infinite y && negative x != negative y then (nanWord w).toBitVec else bits x
  else if infinite y then bits y
  else
    let z := scaled x + scaled y
    if z == 0 then packed w (negative x && negative y) 0
    else ratio w (z < 0) z.natAbs 1

theorem result_add (x y : Value w) : result .add x y = plus x y := by
  rw [result_eq]
  unfold plus
  split
  · rfl
  · rename_i good
    obtain ⟨hl,hr⟩ := Bool.or_eq_false_iff.mp (Bool.eq_false_iff.mpr good)
    cases ax : infinite x <;> cases ay : infinite y
    · rw [finite_value hl ax,finite_value hr ay,exactOp,exact_add,number_ratio]
      exact sum_round w (negative x && negative y) (scaled x + scaled y)
    · rw [finite_value hl ax,inf_value ay,exactOp,Ieee.add,number_inf,inf_bits ay]
      rfl
    · rw [inf_value ax,finite_value hr ay,exactOp,Ieee.add,number_inf,inf_bits ax]
      rfl
    · rw [inf_value ax,inf_value ay,exactOp,Ieee.add]
      by_cases same : negative x = negative y
      · rw [ite_eq_left (beq_iff_eq.mpr same),number_inf,inf_bits ax]
        simp [same]
      · rw [ite_eq_right (by simp [same]),number_invalid]
        simp [same]

#print axioms result_add

end LeanExe.X86.Execution.SSE
