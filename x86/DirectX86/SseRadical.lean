module

public import DirectX86.SseRoot
public import DirectX86.SseSource

@[expose] public section

namespace LeanExe.X86.Execution.SSE
open _root_.X86 _root_.X86.Insn _root_.X86.Demo

set_option maxRecDepth 12000

variable {w : Bool} {x y : Value w} {m n r : Nat} {s : Bool}

def rootMagnitude (w : Bool) (m : Nat) :=
  if m == 0 then signRaw w false
  else
    let r := m * 2^scale w
    let k := shift w (Nat.sqrt r)
    integerRaw w false (Wasm.IEEE32.roundSqrtIntegral r k * 2^k)

theorem root_correct (w : Bool) (nz : m ≠ 0) :
    repr w (rootMagnitude w m) = ratio w false (sticky (m * 2^scale w)) 4 := by
  simp only [rootMagnitude,beq_iff_eq,nz,↓reduceIte,integer_correct,round_root]
  have h := recode w false (sticky (m * 2^scale w)) 4
  rw [sticky_div] at h
  exact h

def sqrtRaw (w : Bool) (a : Raw w) :=
  let x := operand w a
  if nan x then nanRaw w
  else if magnitude x == 0 then a
  else if negative x then nanRaw w
  else if infinite x then a
  else rootMagnitude w (magnitude x)

theorem root_exact (w s : Bool) (m : Nat) :
    Ieee.sqrt (format w) (.finite s m) =
      if s && m != 0 then .invalid else .ratio s (sticky (m * 2^scale w)) 4 := by
  simp only [Ieee.sqrt,sticky,← Nat.mul_assoc]
  rfl

theorem radical_eq (x : Value w) :
    canonical w (radical w Mxcsr.initial x x).value =
      if nan x then (nanWord w).toBitVec else number w (Ieee.sqrt (format w) (decode w x)) := by
  have eval : radical w Mxcsr.initial x x =
      Ieee.unary (format w) Mxcsr.initial (Ieee.sqrt (format w)) x := by cases w <;> rfl
  rw [eval,Ieee.unary,numeric]
  simp [decode]

theorem radical_bits (x : Value w) :
    canonical w (radical w Mxcsr.initial x x).value =
      if nan x then (nanWord w).toBitVec
      else if magnitude x == 0 then bits x
      else if negative x then (nanWord w).toBitVec
      else if infinite x then bits x
      else ratio w false (sticky (magnitude x * 2^scale w)) 4 := by
  rw [radical_eq]
  cases hn : nan x
  · simp only [Bool.false_eq_true,↓reduceIte]
    cases hi : infinite x
    · rw [finite_value hn hi,root_exact]
      by_cases h : magnitude x = 0
      · rw [← zero_bits h]
        simp only [h,Nat.zero_mul,bne_self_eq_false,Bool.and_false,Bool.false_eq_true,
          ↓reduceIte,beq_self_eq_true,number_ratio,show sticky 0 = 0 by decide]
        exact ratio_zero _ _ (by decide)
      · cases negative x <;> simp only [beq_iff_eq,h,bne_iff_ne.mpr h,Bool.and_true,
          Bool.false_eq_true,↓reduceIte,number_ratio,number_invalid]
    · have h := infinity_magnitude hi
      have nz : magnitude x ≠ 0 := by rw [h]; exact Nat.ne_of_gt (ceiling_pos w)
      rw [inf_value hi,← inf_bits hi]
      cases negative x <;> simp only [beq_iff_eq,nz,Bool.false_eq_true,↓reduceIte,
        Ieee.sqrt,number_invalid,number_inf]
  · rfl

theorem repr_root (w : Bool) (a : Raw w) :
    let x := operand w a
    canonical w (radical w Mxcsr.initial x x).value = repr w (sqrtRaw w a) := by
  simp only [radical_bits,sqrtRaw,apply_ite (repr w),repr_nan,operand_repr w a]
  by_cases h : magnitude (operand w a) = 0
  · simp only [h,beq_self_eq_true,↓reduceIte]
  · rw [root_correct w h]

#print axioms repr_root

end LeanExe.X86.Execution.SSE
