module

public import DirectX86.SseDyadic

@[expose] public section

namespace LeanExe.X86.Execution.SSE
open _root_.X86 _root_.X86.Insn _root_.X86.Demo

set_option maxRecDepth 12000

variable {w : Bool} {x y : Value w} {m n r : Nat} {s : Bool}

def bits (x : Value w) : Bits 64 := x.zext 64

theorem restore (x : Value w) :
    encode w (negative x) (exponent x * radix w + fraction x) = x := by
  apply BitVec.eq_of_toNat_eq
  unfold encode exponent fraction negative signCode
  rw [BitVec.toNat_ofNat]
  have core (w : Bool) (n : Nat) (lt : n < 2 ^ width w) :
      ((if 2^(width w-1) ≤ n then 2^(width w-1) else 0) +
          (n / radix w % 2 ^ power w * radix w + n % radix w)) % 2 ^ width w = n := by
    cases w <;> simp [radix,precision,power,width,format,FloatFormat.width,Ieee.single,
      Ieee.double] at * <;> split <;> omega
  simp only [decide_eq_true_eq]
  exact core w _ x.isLt

theorem inf_bits (hi : infinite x = true) :
    packed w (negative x) (infinityCode w) = bits x := by
  obtain ⟨he,hf⟩ := (Bool.and_eq_true _ _).mp hi
  have eq := restore x
  rw [beq_iff_eq.mp he,beq_iff_eq.mp hf,Nat.add_zero] at eq
  unfold packed infinityCode bits
  rw [eq]

theorem magnitude_zero (h : magnitude x = 0) :
    exponent x = 0 ∧ fraction x = 0 := by
  unfold magnitude at h
  split at h
  · rename_i eq
    exact ⟨beq_iff_eq.mp eq,h⟩
  · have := Nat.mul_pos (Nat.add_pos_left (radix_pos w) (fraction x))
      (Nat.two_pow_pos (exponent x - 1))
    omega

theorem zero_bits (h : magnitude x = 0) :
    packed w (negative x) 0 = bits x := by
  obtain ⟨he,hf⟩ := magnitude_zero h
  have eq := restore x
  rw [he,hf,Nat.zero_mul,Nat.add_zero] at eq
  unfold packed bits
  rw [eq]

theorem cannot_nan (hi : infinite x = true) : nan x = false := by
  obtain ⟨_,hf⟩ := (Bool.and_eq_true _ _).mp hi
  simp [nan,beq_iff_eq.mp hf]

theorem finite_value (hn : nan x = false) (hi : infinite x = false) :
    decode w x = .finite (negative x) (magnitude x) := by
  rw [value,hn,hi]
  rfl

theorem inf_value (hi : infinite x = true) : decode w x = .infinity (negative x) := by
  rw [value,cannot_nan hi,hi]
  rfl

def exactOp (w : Bool) : Calculation → FloatValue → FloatValue → ExactResult
  | .add => Ieee.add .nearest
  | .sub => Ieee.sub .nearest
  | .mul => Ieee.mul (format w)
  | .div => Ieee.div (format w)

def result (op : Calculation) (x y : Value w) :=
  canonical w (arithmetic w op.op Mxcsr.initial x y).value

theorem result_eq (op : Calculation) (x y : Value w) :
    result op x y = if nan x || nan y then (nanWord w).toBitVec
      else number w (exactOp w op (decode w x) (decode w y)) := by
  have eval : arithmetic w op.op Mxcsr.initial x y =
      Ieee.binary (format w) Mxcsr.initial (exactOp w op) x y := by
    cases w <;> cases op <;> rfl
  rw [result,eval,Ieee.binary,numeric]
  simp [decode]

#print axioms result_eq
#print axioms restore

end LeanExe.X86.Execution.SSE
