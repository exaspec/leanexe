module

public import DirectX86.SseTest

@[expose] public section

namespace LeanExe.X86.Execution.SSE
open _root_.X86 _root_.X86.Insn _root_.X86.Demo

set_option maxRecDepth 12000

variable {w : Bool} {x y : Value w} {m n r : Nat} {s : Bool}

abbrev precision (w : Bool) := (format w).fraction
abbrev power (w : Bool) := (format w).exponent
abbrev radix (w : Bool) : Nat := 2 ^ precision w
abbrev top (w : Bool) : Nat := 2 ^ power w - 1
abbrev scale (w : Bool) := 2 ^ (power w - 1) - 2 + precision w

def negative (x : Value w) := decide (2 ^ (width w - 1) ≤ x.toNat)
def fraction (x : Value w) := x.toNat % radix w
def exponent (x : Value w) := x.toNat / radix w % 2 ^ power w
def nan (x : Value w) := exponent x == top w && fraction x != 0
def infinite (x : Value w) := exponent x == top w && fraction x == 0

def magnitude (x : Value w) :=
  if exponent x == 0 then fraction x else (radix w + fraction x) * 2 ^ (exponent x - 1)

def signed (s : Bool) (n : Nat) : Int := if s then -(n : Int) else n
def scaled (x : Value w) : Int := signed (negative x) (magnitude x)
def ceiling (w : Bool) := radix w * 2 ^ (top w - 1)

theorem top_pos (w : Bool) : 1 < top w := by cases w <;> decide
theorem radix_pos (w : Bool) : 0 < radix w := Nat.two_pow_pos _
theorem ceiling_pos (w : Bool) : 0 < ceiling w := Nat.mul_pos (radix_pos w) (Nat.two_pow_pos _)

theorem frac_lt (x : Value w) : fraction x < radix w := Nat.mod_lt _ (radix_pos _)

theorem exp_le (x : Value w) : exponent x ≤ top w :=
  Nat.le_sub_one_of_lt (Nat.mod_lt _ (Nat.two_pow_pos _))

theorem bitSign (x : Value w) : Bits.msb x = negative x := by
  apply Eq.trans _ (BitVec.msb_eq_decide x)
  rw [BitVec.msb_eq_getLsbD_last]
  cases w <;> rfl

theorem field (x : Bits n) (k d : Nat) : Bits.field x k d = x.toNat / 2^k % 2^d := by
  simp [Bits.field,Bits.slice,Bits.zext,BitVec.toNat_setWidth,Nat.shiftRight_eq_div_pow]

theorem value (x : Value w) :
    decode w x =
      if nan x then .nan (!Bits.bit x (precision w - 1))
      else if infinite x then .infinity (negative x)
      else .finite (negative x) (magnitude x) := by
  have pos := top_pos w
  unfold decode Ieee.unpack
  rw [bitSign,field,field,Nat.pow_zero,Nat.div_one]
  change (if exponent x == 0 then FloatValue.finite (negative x) (fraction x)
    else if exponent x + 1 != 2 ^ power w then .finite (negative x)
      ((radix w + fraction x) * 2 ^ (exponent x - 1))
    else if fraction x == 0 then .infinity (negative x) else .nan _) = _
  have eq : (exponent x + 1 != 2 ^ power w) = !(exponent x == top w) := by
    apply Bool.eq_iff_iff.mpr
    simp
    unfold top at *
    omega
  rw [eq]
  unfold nan infinite magnitude
  by_cases ht : exponent x = top w
  · simp only [ht,show (top w == 0) = false by simp; omega]
    cases h : fraction x == 0 <;> simp [bne,h]
  · simp [ht]
    split <;> rfl

theorem isNan (x : Value w) : Ieee.isNan (decode w x) = nan x := by
  rw [value]
  cases nan x <;> cases infinite x <;> rfl

theorem infinity_magnitude (hi : infinite x = true) : magnitude x = ceiling w := by
  simp only [infinite,Bool.and_eq_true,beq_iff_eq] at hi
  have := top_pos w
  simp [magnitude,hi.1,hi.2,show top w ≠ 0 by omega,ceiling]

theorem finite_bound (x : Value w) (lt : exponent x < top w) :
    magnitude x < ceiling w := by
  have hf := frac_lt x
  unfold magnitude ceiling
  split
  · exact Nat.lt_of_lt_of_le hf (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _))
  · rename_i h
    have nz : exponent x ≠ 0 := by simpa using h
    have hs : exponent x - 1 + 1 ≤ top w - 1 := by omega
    refine Nat.lt_of_lt_of_le ?_ (Nat.mul_le_mul_left (radix w) (Nat.pow_le_pow_right (by decide) hs))
    rw [Nat.pow_succ,← Nat.mul_assoc, Nat.mul_right_comm, Nat.mul_two]
    exact Nat.mul_lt_mul_of_pos_right (by omega) (Nat.two_pow_pos _)

#print axioms value
#print axioms finite_bound

end LeanExe.X86.Execution.SSE
