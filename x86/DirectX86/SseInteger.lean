module

public import DirectX86.SseRaw

@[expose] public section

namespace LeanExe.X86.Execution.SSE
open _root_.X86 _root_.X86.Insn _root_.X86.Demo

set_option maxRecDepth 12000

variable {w : Bool} {x y : Value w} {m n r : Nat} {s : Bool}

def normalizedField (w s : Bool) (k n : Nat) :=
  if top w ≤ k+1 then infRaw w s else encodeRaw w s (k+1) (n-radix w)

def adjust (w s : Bool) (k n : Nat) :=
  let (j, u) := if n == 2 * radix w then (k+1,radix w) else (k,n)
  normalizedField w s j u

theorem normal_field (w s : Bool) (k : Nat) (lo : radix w ≤ n) (hi : n < 2 * radix w) :
    repr w (normalizedField w s k n) = assemble w s k n := by
  unfold normalizedField assemble infinityCode
  split
  · rename_i h
    have le := Nat.mul_le_mul_right (radix w) h
    rw [Nat.succ_mul] at le
    rw [Nat.min_eq_left (by omega),raw_inf]
    rfl
  · rename_i h
    have le := Nat.mul_le_mul_right (radix w) (Nat.lt_of_not_ge h)
    rw [Nat.succ_mul,Nat.succ_mul] at le
    rw [Nat.min_eq_right (by omega),raw_fields,Nat.succ_mul]
    congr 1
    omega

theorem adjust_correct (w s : Bool) (k : Nat) (lo : radix w ≤ n) (hi : n ≤ 2 * radix w) :
    repr w (adjust w s k n) = assemble w s k n := by
  unfold adjust
  rcases Nat.eq_or_lt_of_le hi with h | h
  · subst n
    rw [ite_eq_left (beq_self_eq_true _),carry]
    exact normal_field _ _ _ (Nat.le_refl _) (by have := radix_pos w; omega)
  · rw [ite_eq_right (by simp [h.ne])]
    exact normal_field _ _ _ lo h

def integerRaw (w s : Bool) (n : Nat) :=
  if n < radix w then encodeRaw w s 0 n
  else if n < 2 * radix w then encodeRaw w s 1 (n - radix w)
  else adjust w s (shift w n) (Wasm.IEEE32.roundShift n (shift w n))

theorem integer_correct (w s : Bool) (n : Nat) :
    repr w (integerRaw w s n) = ratio w s n 1 := by
  have pos := radix_pos w
  by_cases lt : n < 2*radix w
  · rw [small w s lt.le,assemble,Nat.zero_mul,Nat.zero_add]
    have bound : n ≤ infinityCode w :=
      Nat.le_trans lt.le (Nat.mul_le_mul_right _ (top_pos w))
    rw [Nat.min_eq_right bound]
    unfold integerRaw
    split
    · rw [raw_fields,Nat.zero_mul,Nat.zero_add]
    · rename_i h
      rw [raw_fields,Nat.one_mul,Nat.add_sub_of_le (Nat.le_of_not_gt h)]
  · have big : 0 < shift w n := by
      have le : 2^(precision w+1) ≤ n := by rw [Nat.pow_succ']; exact Nat.le_of_not_gt lt
      have := (Nat.le_log2 (Nat.lt_of_lt_of_le (Nat.two_pow_pos _) le).ne').mpr le
      unfold shift
      omega
    obtain ⟨lhs,rhs⟩ := quotient_bounds w n 1
    simp only [Nat.div_one,Nat.one_mul] at lhs rhs
    rw [integerRaw,ite_eq_right (by omega),ite_eq_right lt,round_shift _ big,ratio_int]
    exact adjust_correct _ _ _ (lhs big.ne') rhs

theorem round32 (s : Bool) (n : Nat) :
    (Wasm.IEEE32.roundScaledMagnitude s n).toUInt64.toBitVec = ratio false s n 1 :=
  integer_correct false s n

theorem round64 (s : Bool) (n : Nat) :
    (Wasm.IEEE64.roundScaledMagnitude s n).toBitVec = ratio true s n 1 :=
  integer_correct true s n

#print axioms round32
#print axioms round64

end LeanExe.X86.Execution.SSE
