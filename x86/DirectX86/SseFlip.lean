module

public import DirectX86.SseAdd

@[expose] public section

namespace LeanExe.X86.Execution.SSE
open _root_.X86 _root_.X86.Insn _root_.X86.Demo

set_option maxRecDepth 12000

variable {w : Bool} {x y : Value w} {m n r : Nat} {s : Bool}

def flip (x : Value w) :=
  encode w (!negative x) (exponent x * radix w + fraction x)

theorem flip_fields (x : Value w) :
    negative (flip x) = !negative x ∧ exponent (flip x) = exponent x ∧
      fraction (flip x) = fraction x := by
  exact encode_fields _ _ _ (exp_le x) (frac_lt x) _

theorem flip_nan (x : Value w) : nan (flip x) = nan x := by
  rw [nan,(flip_fields x).2.1,(flip_fields x).2.2]
  rfl

theorem flip_decode (ok : nan x = false) :
    decode w (flip x) = Ieee.negate (decode w x) := by
  obtain ⟨s,e,f⟩ := flip_fields x
  rw [value,value,flip_nan,ok]
  simp only [Bool.false_eq_true,↓reduceIte,magnitude,infinite,s,e,f]
  split <;> rename_i h <;> simp only [h,↓reduceIte] <;> rfl

theorem result_sub (x y : Value w) :
    result .sub x y = result .add x (flip y) := by
  rw [result_eq,result_eq,flip_nan]
  cases hn : nan y
  · rw [flip_decode hn]
    rfl
  · simp

theorem flip32 (x : UInt32) : (Wasm.IEEE32.negate x).toBitVec = flip (w := false) x.toBitVec := by
  exact congrArg (BitVec.ofNat 32) (Nat.add_assoc (if !Wasm.IEEE32.sign x then 2^31 else 0)
    (Wasm.IEEE32.exponent x * 2^23) (Wasm.IEEE32.fraction x))

theorem flip64 (x : UInt64) : (Wasm.IEEE64.negate x).toBitVec = flip (w := true) x.toBitVec := by
  exact congrArg (BitVec.ofNat 64) (Nat.add_assoc (if !Wasm.IEEE64.sign x then 2^63 else 0)
    (Wasm.IEEE64.exponent x * 2^52) (Wasm.IEEE64.fraction x))

#print axioms result_sub

end LeanExe.X86.Execution.SSE
