module

public import DirectX86.SseRatio

@[expose] public section

namespace LeanExe.X86.Execution.SSE
open _root_.X86 _root_.X86.Insn _root_.X86.Demo

set_option maxRecDepth 12000

variable {w : Bool} {x y : Value w} {m n r : Nat} {s : Bool}

variable {k : Nat}

theorem integral_shift (m k : Nat) :
    (if k == 0 then m else Wasm.IEEE32.roundShift m k) = round m (2^k) := by
  by_cases z : k = 0
  · simp [z,round_one]
  · rw [ite_eq_right (by simp [z]),round_shift _ (Nat.pos_of_ne_zero z)]

theorem extra_shift (m : Nat) (nz : r ≠ 0) :
    Wasm.IEEE32.roundShift m (k+r) = round m (2^k * 2^r) := by
  rw [round_shift _ (by omega),Nat.pow_add]

theorem dyadic32 (s : Bool) (m k : Nat) :
    (Wasm.IEEE32.roundDyadicMagnitude s m k).toUInt64.toBitVec = ratio false s m (2^k) := by
  unfold Wasm.IEEE32.roundDyadicMagnitude
  by_cases z : m = 0
  · subst m
    rw [ratio_zero _ _ (Nat.two_pow_pos _)]
    cases s <;> rfl
  rw [ite_eq_right (by simp [z])]
  dsimp only
  have same : shift false (m/2^k) = m.log2 - (k+23) := shift_div false m k
  rw [← same]
  split
  · rename_i hz
    rw [round32,integral_shift]
    exact small_quotient _ _ _ _ (beq_iff_eq.mp hz)
  · rename_i nz
    have pos : shift false (m/2^k) ≠ 0 := fun h => nz (beq_iff_eq.mpr h)
    rw [extra_shift _ pos]
    exact adjust_quotient _ _ _ _ pos

theorem dyadic64 (s : Bool) (m k : Nat) :
    (Wasm.IEEE64.roundDyadicMagnitude s m k).toBitVec = ratio true s m (2^k) := by
  unfold Wasm.IEEE64.roundDyadicMagnitude
  by_cases z : m = 0
  · subst m
    rw [ratio_zero _ _ (Nat.two_pow_pos _)]
    cases s <;> rfl
  rw [ite_eq_right (by simp [z])]
  dsimp only
  have same : shift true (m/2^k) = m.log2 - (k+52) := shift_div true m k
  rw [round64,← same]
  split
  · rename_i hz
    rw [integral_shift]
    exact small_quotient _ _ _ _ (beq_iff_eq.mp hz)
  · rename_i nz
    have pos : shift true (m/2^k) ≠ 0 := fun h => nz (beq_iff_eq.mpr h)
    rw [extra_shift _ pos]
    exact recode _ _ _ _

#print axioms dyadic32
#print axioms dyadic64

end LeanExe.X86.Execution.SSE
