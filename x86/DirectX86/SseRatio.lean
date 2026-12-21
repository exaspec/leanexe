module

public import DirectX86.SseInteger

@[expose] public section

namespace LeanExe.X86.Execution.SSE
open _root_.X86 _root_.X86.Insn _root_.X86.Demo

set_option maxRecDepth 12000

variable {w : Bool} {x y : Value w} {m n r : Nat} {s : Bool}

variable {k : Nat}

theorem shift_div (w : Bool) (m k : Nat) :
    shift w (m/2^k) = m.log2 - (k + precision w) := by
  have hle (i : Nat) (hi : 0 < i) :
      i ≤ (m/2^k).log2 ↔ i+k ≤ m.log2 := by
    by_cases mz : m = 0
    · simp [mz]; omega
    have eq := Nat.le_log2 (n := m) (k := i+k) mz
    rw [eq,Nat.pow_add,← Nat.le_div_iff_mul_le (Nat.two_pow_pos _)]
    by_cases zero : m / 2^k = 0
    · rw [zero,Nat.log2_zero]
      simp [hi.ne']
    exact Nat.le_log2 zero
  unfold shift
  by_cases h : 0 < (m / 2^k).log2
  · have l := (hle _ h).mp (Nat.le_refl _)
    have u := mt (hle ((m / 2^k).log2+1) (Nat.succ_pos _)).mpr
      (Nat.not_succ_le_self _)
    omega
  · have u := mt (hle 1 (by decide)).mpr h
    omega

theorem small_quotient (w s : Bool) (m n : Nat) (hz : shift w (m/n) = 0) :
    ratio w s (round m n) 1 = ratio w s m n := by
  simpa only [hz,Nat.pow_zero,Nat.mul_one] using recode w s m n

theorem adjust_quotient (w s : Bool) (m n : Nat) (nz : shift w (m/n) ≠ 0) :
    let k := shift w (m/n)
    repr w (adjust w s k (round m (n * 2^k))) = ratio w s m n := by
  obtain ⟨lo,hi⟩ := quotient_bounds w m n
  exact adjust_correct _ _ _ (lo nz) hi

theorem divide32 (s : Bool) (m : Nat) (pos : 0 < n) :
    (Wasm.IEEE32.roundRationalMagnitude s m n).toUInt64.toBitVec = ratio false s m n := by
  unfold Wasm.IEEE32.roundRationalMagnitude
  by_cases z : m = 0
  · subst m
    rw [ratio_zero _ _ pos]
    cases s <;> rfl
  rw [ite_eq_right (by simp [z]),ite_eq_right (by simp [pos.ne'])]
  dsimp only
  have same : shift false (m/n) = (m/n).log2 - 23 := rfl
  rw [← same]
  split
  · rename_i hz
    rw [round32,round_quotient _ pos]
    exact small_quotient _ _ _ _ (beq_iff_eq.mp hz)
  · rename_i nz
    rw [round_quotient _ (Nat.mul_pos pos (Nat.two_pow_pos _))]
    exact adjust_quotient _ _ _ _ (fun h => nz (beq_iff_eq.mpr h))

theorem divide64 (s : Bool) (m : Nat) (pos : 0 < n) :
    (Wasm.IEEE64.roundRationalMagnitude s m n).toBitVec = ratio true s m n := by
  unfold Wasm.IEEE64.roundRationalMagnitude
  by_cases z : m = 0
  · subst m
    rw [ratio_zero _ _ pos]
    cases s <;> rfl
  rw [ite_eq_right (by simp [z]),ite_eq_right (by simp [pos.ne'])]
  dsimp only
  rw [round64,← show shift true (m/n) = (m/n).log2 - 52 from rfl]
  split
  · rename_i hz
    rw [round_quotient _ pos]
    exact small_quotient _ _ _ _ (beq_iff_eq.mp hz)
  · rw [round_quotient _ (Nat.mul_pos pos (Nat.two_pow_pos _))]
    exact recode _ _ _ _

#print axioms divide32
#print axioms divide64

end LeanExe.X86.Execution.SSE
