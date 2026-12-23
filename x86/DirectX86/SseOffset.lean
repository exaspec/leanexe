module

public import DirectX86.SseThreshold

@[expose] public section

namespace LeanExe.X86.Execution.SSE
open _root_.X86 _root_.X86.Insn _root_.X86.Demo

set_option maxRecDepth 12000

variable {w : Bool} {x y : Value w} {m n r : Nat} {s : Bool}

theorem quantum (x : Value w) :
    magnitude x / 2 ^ shift w (magnitude x) * 2 ^ shift w (magnitude x) = magnitude x := by
  rw [magnitude]
  have f := frac_lt x
  have r := radix_pos w
  split
  · rw [shift_small (w := w) (show fraction x < 2*radix w by omega)]
    simp
  · have lo : radix w ≤ radix w + fraction x := by omega
    rw [shift_eq lo (by omega),Nat.mul_div_cancel _ (Nat.two_pow_pos _)]

theorem offset_scale (w : Bool) :
    threshold w 63 = radix w * 2^(highShift w+1) := by
  unfold threshold radix unit
  rw [← Nat.pow_add,← Nat.pow_add]
  exact congrArg (fun k : Nat => 2^k) (by cases w <;> rfl)

theorem offset_shift (lo : threshold w 63 ≤ m) (hi : m < threshold w 64) :
    shift w m = highShift w + 1 := by
  have pos : 0 < m := Nat.lt_of_lt_of_le (Nat.mul_pos (Nat.two_pow_pos _) (positive _)) lo
  have h : m.log2 = 63 + scale w := by
    rw [Nat.log2_eq_iff pos.ne',Nat.pow_add 2 63 (scale w),
      show 63+scale w+1 = 64+scale w by omega,Nat.pow_add 2 64 (scale w)]
    exact ⟨lo,hi⟩
  rw [shift,h]
  cases w <;> rfl

theorem offset_exact (x : Value w)
    (lo : threshold w 63 ≤ magnitude x) (hi : magnitude x < threshold w 64)
    (eq : bits y = ratio w false (magnitude x - threshold w 63) 1) :
    decode w y = .finite false (magnitude x - threshold w 63) := by
  have h := quantum x
  have b := shift_lt w (magnitude x)
  have k := offset_shift lo hi
  rw [k] at h b
  let u := 2 ^ (highShift w + 1)
  have sub : magnitude x - threshold w 63 = (magnitude x / u - radix w) * u := by
    rw [Nat.sub_mul,h,offset_scale]
  rw [sub] at eq ⊢
  exact decode_exact _ (k := highShift w+1) (shift_bound w) (by unfold u; omega) eq

theorem sub_offset (h : decode w x = .finite false (magnitude x))
    (lo : threshold w 63 ≤ magnitude x) (hi : magnitude x < threshold w 64) :
    decode w (computed .sub x (point w (limitWord w false))) =
      .finite false (magnitude x - threshold w 63) := by
  refine offset_exact x lo hi (finite_bits .sub h (limit63 w).1 ?_)
  simp only [exactOp,Ieee.sub,Ieee.negate,Ieee.add,Ieee.away]
  rcases Nat.eq_or_lt_of_le lo with eq | lt
  · simp [eq]
  · simp [lt,lt.ne']

#print axioms sub_offset
#print axioms offset_exact

end LeanExe.X86.Execution.SSE
