module

public import DirectX86.SseRound

@[expose] public section

namespace LeanExe.X86.Execution.SSE
open _root_.X86 _root_.X86.Insn _root_.X86.Demo

set_option maxRecDepth 12000

variable {w : Bool} {x y : Value w} {m n r : Nat} {s : Bool}

variable {k : Nat}

theorem shift_lt (w : Bool) (n : Nat) :
    n / 2 ^ shift w n < 2 * radix w := by
  apply (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)).mpr
  unfold radix
  rw [Nat.mul_assoc,← Nat.pow_add,← Nat.pow_succ']
  exact Nat.lt_of_lt_of_le Nat.lt_log2_self
    (Nat.pow_le_pow_right (by decide) (by unfold shift; omega))

theorem shift_ge (nz : shift w n ≠ 0) :
    radix w ≤ n / 2 ^ shift w n := by
  have h : n ≠ 0 := by intro e; simp [shift,e] at nz
  apply (Nat.le_div_iff_mul_le (Nat.two_pow_pos _)).mpr
  unfold radix
  rw [← Nat.pow_add]
  apply (Nat.le_log2 h).mp
  unfold shift at *
  omega

theorem quotient_bounds (w : Bool) (m n : Nat) :
    let k := shift w (m/n)
    let v := round m (n*2^k)
    (k ≠ 0 → radix w ≤ v) ∧ v ≤ 2 * radix w := by
  let k := shift w (m/n)
  obtain ⟨l,h⟩ := round_bounds m (n*2^k)
  rw [← Nat.div_div_eq_div_mul] at l h
  exact ⟨fun nz => Nat.le_trans (shift_ge nz) l,
    Nat.le_trans h (shift_lt w (m/n))⟩

theorem shift_eq (lo : radix w ≤ n) (hi : n < 2 * radix w) (k : Nat) :
    shift w (n * 2^k) = k := by
  have pos := Nat.mul_pos (Nat.lt_of_lt_of_le (radix_pos w) lo) (Nat.two_pow_pos k)
  have log : Nat.log2 (n*2^k) = precision w + k := by
    rw [Nat.log2_eq_iff pos.ne']
    constructor
    · rw [Nat.pow_add]
      exact Nat.mul_le_mul_right _ lo
    · rw [Nat.pow_succ',Nat.pow_add,← Nat.mul_assoc]
      exact Nat.mul_lt_mul_of_pos_right hi (Nat.two_pow_pos k)
  rw [shift,log,Nat.add_sub_cancel_left]

theorem shift_small (hi : n < 2 * radix w) : shift w n = 0 := by
  by_cases zero : n = 0
  · simp [shift,zero]
  · have lt : n.log2 < precision w + 1 := by
      rw [Nat.log2_lt zero,Nat.pow_succ']
      exact hi
    exact Nat.sub_eq_zero_of_le (Nat.le_of_lt_succ lt)

theorem carry (w s : Bool) (k : Nat) :
    assemble w s k (2*radix w) = assemble w s (k+1) (radix w) := by
  unfold assemble
  rw [Nat.succ_mul k,Nat.two_mul,Nat.add_assoc]

theorem shifted (s : Bool) (k : Nat) (lo : radix w ≤ n) (hi : n ≤ 2 * radix w) :
    ratio w s (n * 2 ^ k) 1 = assemble w s k n := by
  have normal (j v : Nat) (low : radix w ≤ v) (high : v < 2*radix w) :
      ratio w s (v * 2 ^ j) 1 = assemble w s j v := by
    rw [ratio_int,shift_eq low high,round_exact _ (Nat.two_pow_pos _)]
  rcases Nat.eq_or_lt_of_le hi with h | h
  · subst n
    rw [carry, Nat.mul_comm 2, Nat.mul_assoc, ← Nat.pow_succ']
    exact normal _ _ (Nat.le_refl _) (by have := radix_pos w; omega)
  · exact normal k _ lo h

theorem small (w s : Bool) (hi : n ≤ 2 * radix w) :
    ratio w s n 1 = assemble w s 0 n := by
  rcases Nat.eq_or_lt_of_le hi with h | h
  · have lo : radix w ≤ n := by omega
    simpa using shifted s 0 lo hi
  · rw [ratio_int,shift_small h,Nat.pow_zero,round_one]

theorem recode (w s : Bool) (m n : Nat) :
    let k := shift w (m/n)
    ratio w s (round m (n*2^k) * 2^k) 1 = ratio w s m n := by
  obtain ⟨lo,hi⟩ := quotient_bounds w m n
  by_cases zero : shift w (m/n) = 0
  · simp only [ratio,zero,Nat.pow_zero,Nat.mul_one] at *
    exact small w s hi
  · exact shifted s _ (lo zero) hi

#print axioms shifted
#print axioms recode

end LeanExe.X86.Execution.SSE
