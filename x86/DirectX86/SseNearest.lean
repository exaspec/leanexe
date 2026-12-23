module

public import DirectX86.SseSource

@[expose] public section

namespace LeanExe.X86.Execution.SSE
open _root_.X86 _root_.X86.Insn _root_.X86.Demo

set_option maxRecDepth 12000

def nearestExact (x : Value false) :=
  Ieee.exactly (Ieee.roundToMultiple .nearest (2^149) (decode false x))

theorem nearest_eq (x : Value false) :
    canonical false (nearestOp Mxcsr.initial x x).value =
      if nan x then (nanWord false).toBitVec else number false (nearestExact x) := by
  have h := numeric false [x] (nearestExact x)
  rw [List.any_cons,List.any_nil,Bool.or_false] at h
  exact h

def nearestRaw (x : Value false) : Bits 64 :=
  if nan x then (nanWord false).toBitVec
  else if infinite x then bits x
  else if magnitude x == 0 then bits x
  else ratio false (negative x) (round (magnitude x) (2^149) * 2^149) 1

theorem nearest_bits (x : Value false) :
    canonical false (nearestOp Mxcsr.initial x x).value = nearestRaw x := by
  rw [nearest_eq,nearestRaw]
  split
  · rfl
  · rename_i h
    cases hi : infinite x
    · rw [nearestExact,finite_value (Bool.eq_false_iff.mpr h) hi,Ieee.roundToMultiple,
        Ieee.exactly,number_ratio]
      simp only [Bool.false_eq_true,↓reduceIte,beq_iff_eq]
      split
      · rename_i z
        rw [← zero_bits z,z,show Ieee.roundDiv .nearest (negative x) 0 (2^149) = 0 from rfl,
          Nat.zero_mul,ratio_zero _ _ (by decide)]
      · rfl
    · rw [nearestExact,inf_value hi,Ieee.roundToMultiple,Ieee.exactly,number_inf,inf_bits hi]
      · rfl
      · intros _ _ he
        contradiction

theorem nearest32 (x : UInt32) :
    canonical false (nearestOp Mxcsr.initial x.toBitVec x.toBitVec).value =
      (Wasm.f32Nearest x).toUInt64.toBitVec := by
  refine (nearest_bits (operand false x)).trans ?_
  erw [nearestRaw,← operand_repr false x]
  simp only [Wasm.f32Nearest,Wasm.IEEE32.nearest,Wasm.IEEE32.roundIntegral,
    Wasm.IEEE32.roundIntegralFinite,apply_ite UInt32.toUInt64,apply_ite UInt64.toBitVec,
    round32,round_shift _ (by decide : 0 < 149)]
  rfl

#print axioms nearest32

end LeanExe.X86.Execution.SSE
