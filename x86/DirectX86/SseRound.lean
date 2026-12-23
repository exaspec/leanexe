module

public import DirectX86.SseNan

@[expose] public section

namespace LeanExe.X86.Execution.SSE
open _root_.X86 _root_.X86.Insn _root_.X86.Demo

set_option maxRecDepth 12000

variable {w : Bool} {x y : Value w} {m n r : Nat} {s : Bool}

def round (m n : Nat) := Ieee.roundDiv .nearest false m n

def shift (w : Bool) (n : Nat) := n.log2 - precision w

def assemble (w s : Bool) (k n : Nat) :=
  packed w s (min (infinityCode w) (k * radix w + n))

def ratio (w s : Bool) (m n : Nat) :=
  let k := shift w (m/n)
  assemble w s k (round m (n * 2^k))

def roundedCode (w : Bool) (m n : Nat) :=
  let k := shift w (m/n)
  k * radix w + round m (n * 2^k)

theorem round_value (w s : Bool) (m n : Nat) :
    (Ieee.round (format w) Mxcsr.initial s m n).value =
      Ieee.pack (format w) s (min (infinityCode w) (roundedCode w m n)) := by
  unfold Ieee.round
  simp only [Mxcsr.initial, Table.get_const, Bool.not_true, Bool.and_false,
    Bool.false_eq_true,↓reduceIte,leb_iff]
  split
  · rename_i le
    rw [Nat.min_eq_left (show infinityCode w ≤ roundedCode w m n from le)]
    rfl
  · rename_i lt
    rw [Nat.min_eq_right (Nat.le_of_not_le (show ¬infinityCode w ≤ roundedCode w m n from lt))]
    rfl

theorem round_bits (w s : Bool) (m n : Nat) :
    (Ieee.round (format w) Mxcsr.initial s m n).value.zext 64 = ratio w s m n := by
  rw [round_value,pack_eq _ _ (Nat.lt_of_le_of_lt (Nat.min_le_left _ _) (maxCode w))]
  rfl

theorem rounded (w s : Bool) (m n : Nat) :
    canonical w (Ieee.round (format w) Mxcsr.initial s m n).value = ratio w s m n := by
  rw [round_value]
  exact canonical_pack _ _ (Nat.min_le_left _ _)

theorem number_ratio (w s : Bool) (m n : Nat) :
    number w (.ratio s m n) = ratio w s m n := rounded w s m n

theorem number_inf (w s : Bool) :
    number w (.infinite s) = packed w s (infinityCode w) :=
  canonical_pack _ _ (Nat.le_refl (infinityCode w))

theorem number_div0 (w s : Bool) :
    number w (.dividedByZero s) = packed w s (infinityCode w) :=
  canonical_pack _ _ (Nat.le_refl (infinityCode w))

theorem number_invalid (w : Bool) : number w .invalid = (nanWord w).toBitVec :=
  canonical_default w

theorem round_bounds (m n : Nat) : m/n ≤ round m n ∧ round m n ≤ m/n+1 := by
  simp only [round,Ieee.roundDiv]
  split
  · exact ⟨Nat.le_succ _,Nat.le_refl _⟩
  · exact ⟨Nat.le_refl _,Nat.le_succ _⟩

theorem round_exact (m : Nat) (pn : 0 < n) : round (m*n) n = m := by
  unfold round Ieee.roundDiv
  simp [Nat.mul_div_cancel _ pn,pn.ne']

theorem round_quotient (m : Nat) (pn : 0 < n) :
    Wasm.IEEE32.roundQuotient m n = round m n := by
  simp [Wasm.IEEE32.roundQuotient,round,Ieee.roundDiv,pn.ne']
  repeat' first | rfl | omega | split

theorem round_shift (m : Nat) (pn : 0 < n) :
    Wasm.IEEE32.roundShift m n = round m (2^n) := by
  have twice : 2^n = 2^(n-1) * 2 := by rw [← Nat.pow_succ,show (n-1).succ = n by omega]
  have half : 2^n / 2 = 2^(n-1) := by rw [twice,Nat.mul_div_cancel _ (by decide)]
  simp [Wasm.IEEE32.roundShift,round,Ieee.roundDiv,half]
  repeat' first | rfl | omega | split

theorem round_one (m : Nat) : round m 1 = m := by simpa using round_exact m (n := 1) (by decide)

theorem ratio_int (w s : Bool) (m : Nat) :
    ratio w s m 1 = assemble w s (shift w m) (round m (2 ^ shift w m)) := by
  simp [ratio]

theorem ratio_zero (w s : Bool) (pn : 0 < n) : ratio w s 0 n = packed w s 0 := by
  have zero : round 0 n = 0 := by simpa using round_exact 0 pn
  simp [ratio,shift,assemble,zero]

#print axioms rounded
#print axioms round_shift
#print axioms round_quotient

end LeanExe.X86.Execution.SSE
