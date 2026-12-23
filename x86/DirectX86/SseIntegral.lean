module

public import DirectX86.SseConvertValue
public import DirectX86.SseInteger

@[expose] public section

namespace LeanExe.X86.Execution.SSE
open _root_.X86 _root_.X86.Insn _root_.X86.Demo

set_option maxRecDepth 12000

variable {w : Bool} {x y : Value w} {m n r : Nat} {s : Bool}

theorem int_ratio (w : Bool) (n : Int) :
    (fromSigned w n).zext 64 = ratio w (n < 0) (n.natAbs * 2^scale w) 1 := by
  unfold fromSigned Ieee.ofInt
  rw [round_bits]
  rfl

theorem signed32 (x : UInt32) :
    Bits.toInt x.toBitVec = Wasm.IEEE32.signedI32Value x := by
  rw [Bits.toInt,BitVec.toInt_eq_msb_cond,BitVec.msb_eq_decide]
  rfl

theorem convert32 (x : UInt32) :
    (fromSigned false (Bits.toInt x.toBitVec)).zext 64 =
      (Wasm.f32ConvertI32S x).toUInt64.toBitVec := by
  rw [signed32,int_ratio]
  exact (round32 _ _).symm

theorem natural (w : Bool) (n : Nat) :
    (fromSigned w n).zext 64 = ratio w false (n * 2^scale w) 1 := by
  rw [int_ratio,decide_eq_false (by omega : ¬(n : Int) < 0)]
  rfl

theorem unsigned32 (x : UInt64) :
    (fromSigned false x.toNat).zext 64 = (Wasm.f32ConvertI64U x).toUInt64.toBitVec := by
  rw [natural]
  exact (round32 _ _).symm

set_option exponentiation.threshold 1074 in
theorem unsigned64 (x : UInt64) :
    (fromSigned true x.toNat).zext 64 = (Wasm.f64ConvertI64U x).toBitVec := by
  rw [natural]
  exact (round64 _ _).symm

#print axioms convert32
#print axioms unsigned32
#print axioms unsigned64

end LeanExe.X86.Execution.SSE
