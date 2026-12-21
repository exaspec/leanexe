module

public import DirectX86.SseExact

@[expose] public section

namespace LeanExe.X86.Execution.SSE
open _root_.X86 _root_.X86.Insn _root_.X86.Demo

set_option maxRecDepth 12000

variable {w : Bool} {x y : Value w} {m n r : Nat} {s : Bool}

variable {k : Nat}

theorem inject_bits (h : bits x = bits y) : x = y := by
  have d : width w ≤ 64 := by cases w <;> decide
  have e := congrArg (Bits.zext (width w)) h
  simp only [bits,lower _ d] at e
  simpa [Bits.zext] using e

theorem decode_code (s : Bool) (bound : k < top w) (small : n < radix w)
    (eq : bits x = packed w s (k*radix w + n)) :
    decode w x = .finite s (if k = 0 then n else (radix w + n) * 2^(k-1)) := by
  have h : x = encode w s (k*radix w+n) := inject_bits eq
  obtain ⟨sgn,e,f⟩ := encode_fields w _ _ bound.le small s
  rw [h,value]
  simp [nan,infinite,magnitude,e,f,sgn,bound.ne]

theorem decode_normal (s : Bool) (bound : k+1 < top w)
    (lo : radix w ≤ n) (hi : n < 2 * radix w)
    (eq : bits x = assemble w s k n) :
    decode w x = .finite s (n*2^k) := by
  have lim : k * radix w + n ≤ infinityCode w := by
    have h := Nat.mul_le_mul_right (radix w) bound
    rw [Nat.succ_mul,Nat.succ_mul] at h
    unfold infinityCode
    omega
  have diff : n - radix w < radix w := by omega
  rw [assemble,Nat.min_eq_right lim,show k*radix w+n = (k+1)*radix w + (n-radix w)
    by rw [Nat.succ_mul]; omega] at eq
  rw [decode_code _ bound diff eq]
  simp [Nat.add_sub_of_le lo]

theorem decode_assembled (s : Bool) (bound : k+2 < top w)
    (lo : radix w ≤ n) (hi : n ≤ 2 * radix w)
    (eq : bits x = assemble w s k n) :
    decode w x = .finite s (n*2^k) := by
  rcases Nat.eq_or_lt_of_le hi with h|h
  · subst n
    rw [carry] at eq
    rw [Nat.mul_comm 2,Nat.mul_assoc,← Nat.pow_succ']
    exact decode_normal _ bound (Nat.le_refl _) (by have := radix_pos w; omega) eq
  · exact decode_normal _ (by omega) lo h eq

theorem decode_small (s : Bool) (hi : n ≤ 2 * radix w)
    (eq : bits x = ratio w s n 1) : decode w x = .finite s n := by
  rw [small w s hi] at eq
  by_cases lo : radix w ≤ n
  · simpa using decode_assembled _ (by cases w <;> decide) lo hi eq
  · have lim : n ≤ infinityCode w := by
      unfold infinityCode
      exact Nat.le_trans (Nat.le_of_not_le lo) (Nat.le_mul_of_pos_left _ (by have := top_pos w; omega))
    rw [assemble,Nat.zero_mul,Nat.zero_add,Nat.min_eq_right lim] at eq
    simpa using decode_code s (k := 0) (by have := top_pos w; omega) (Nat.lt_of_not_le lo)
      (by simpa using eq : bits x = packed w s (0*radix w+n))

theorem decode_exact (s : Bool) (bound : k+2 < top w) (hi : n ≤ 2 * radix w)
    (eq : bits x = ratio w s (n*2^k) 1) : decode w x = .finite s (n*2^k) := by
  induction k generalizing n with
  | zero =>
    simp only [Nat.pow_zero,Nat.mul_one] at *
    exact decode_small _ hi eq
  | succ k ih =>
    by_cases lo : radix w ≤ n
    · rw [shifted s _ lo hi] at eq
      exact decode_assembled _ bound lo hi eq
    · rw [Nat.pow_succ',← Nat.mul_assoc] at eq ⊢
      exact ih (by omega) (by omega) eq

#print axioms decode_exact
#print axioms decode_assembled

end LeanExe.X86.Execution.SSE
