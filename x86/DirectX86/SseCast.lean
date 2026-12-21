module

public import DirectX86.SseConvertValue
public import DirectX86.SseSource
public import DirectX86.SseHalf

@[expose] public section

namespace LeanExe.X86.Execution.SSE
open _root_.X86 _root_.X86.Insn _root_.X86.Demo

set_option maxRecDepth 12000

variable {w : Bool} {x y : Value w} {m n r : Nat} {s : Bool}

theorem cast_nan (dst s : Bool) (lt : n < radix dst) :
    canonical dst (Ieee.quiet (format dst)
      (Ieee.pack (format dst) s (infinityCode dst + n))) = (nanWord dst).toBitVec := by
  have bound : infinityCode dst + n < 2^(width dst - 1) := by
    cases dst <;> simp [infinityCode,radix,top,precision,power,width,format,FloatFormat.width,
      Ieee.single,Ieee.double] at * <;> omega
  have fields := encode_fields dst _ _ (Nat.le_refl _) lt s
  rw [pack_eq _ _ bound,canonical,isNan,infinityCode,quiet_nan _ fields.2.1,ite_eq_left rfl]

theorem payload (dst : Bool) (x : Value w) :
    Bits.field x 0 (precision w) * radix dst / radix w < radix dst := by
  rw [field,Nat.pow_zero,Nat.div_one]
  apply (Nat.div_lt_iff_lt_mul (radix_pos _)).mpr
  rw [Nat.mul_comm (radix dst)]
  exact Nat.mul_lt_mul_of_pos_right (frac_lt x) (radix_pos dst)

def converted (dst : Bool) (x : Value w) :=
  if nan x then (nanWord dst).toBitVec
  else if infinite x then packed dst (negative x) (infinityCode dst)
  else ratio dst (negative x) (magnitude x * 2^scale dst) (2^scale w)

theorem conversion (dst : Bool) (x : Value w) :
    canonical dst (Ieee.convert (format w) (format dst) Mxcsr.initial x).value =
      converted dst x := by
  have test : Ieee.isNan (Ieee.unpack (format w) Mxcsr.initial x) = nan x := isNan x
  cases hn : nan x
  · simp only [converted,Ieee.convert,test,hn,Bool.false_eq_true,↓reduceIte,finish]
    cases hi : infinite x
    · have h : Ieee.unpack (format w) Mxcsr.initial x =
        .finite (negative x) (magnitude x) := finite_value hn hi
      rw [h,Ieee.exactly,Ieee.inUnitsOf,Ieee.scale,number_ratio,Nat.one_mul]
      rfl
    · have h : Ieee.unpack (format w) Mxcsr.initial x =
        .infinity (negative x) := inf_value hi
      rw [h,ite_eq_left rfl]
      exact number_inf _ _
  · simp only [converted,Ieee.convert,test,hn,↓reduceIte]
    exact cast_nan _ _ (payload dst x)

def castRaw (w : Bool) (a : Raw w) : Raw (!w) :=
  let x := operand w a
  if nan x then nanRaw (!w)
  else if infinite x then infRaw (!w) (negative x)
  else ratioRaw (!w) (negative x) (magnitude x * 2^scale (!w)) (2^scale w)

theorem cast_source (w : Bool) (a : Raw w) :
    canonical (!w) (castBits w (operand w a)) = repr (!w) (castRaw w a) := by
  simp only [castBits,conversion,converted,castRaw,apply_ite (repr (!w)),repr_nan,
    raw_inf,repr_ratio _ _ _ (Nat.two_pow_pos _)]

theorem scale_ratio (w s : Bool) (n d : Nat) {m : Nat} (pos : 0 < m) :
    ratio w s (n*m) (d*m) = ratio w s n d := by
  simp only [ratio, Nat.mul_div_mul_right _ _ pos]
  rw [Nat.mul_right_comm d, scale_round n _ pos]

def promote (x : UInt32) : UInt64 :=
  if Wasm.IEEE32.isNaN x then Wasm.IEEE64.canonicalNaN
  else if Wasm.IEEE32.isInfinite x then Wasm.IEEE64.infinity (Wasm.IEEE32.sign x)
  else Wasm.IEEE64.roundScaledMagnitude (Wasm.IEEE32.sign x)
    (Wasm.IEEE32.scaledMagnitude x * 2^925)

def demote (x : UInt64) : UInt32 :=
  if Wasm.IEEE64.isNaN x then Wasm.IEEE32.canonicalNaN
  else if Wasm.IEEE64.isInfinite x then Wasm.IEEE32.infinity (Wasm.IEEE64.sign x)
  else Wasm.IEEE32.roundDyadicMagnitude (Wasm.IEEE64.sign x)
    (Wasm.IEEE64.scaledMagnitude x) 925

set_option exponentiation.threshold 1074

theorem scale_up (s : Bool) (n : Nat) :
    Wasm.IEEE64.roundRationalMagnitude s (n * 2^1074) (2^149) =
      Wasm.IEEE64.roundScaledMagnitude s (n * 2^925) := by
  apply UInt64.toBitVec_inj.mp
  rw [divide64 _ _ (Nat.two_pow_pos _), round64, show 1074 = 925+149 by rfl,
    Nat.pow_add, ← Nat.mul_assoc]
  simpa only [Nat.one_mul] using scale_ratio true s (n * 2^925) 1 (Nat.two_pow_pos 149)

theorem scale_down (s : Bool) (n : Nat) :
    Wasm.IEEE32.roundRationalMagnitude s (n * 2^149) (2^1074) =
      Wasm.IEEE32.roundDyadicMagnitude s n 925 := by
  apply UInt32.toUInt64_inj.mp
  apply UInt64.toBitVec_inj.mp
  rw [divide32 _ _ (Nat.two_pow_pos _), dyadic32, show 1074 = 925+149 by rfl,
    Nat.pow_add, scale_ratio _ _ _ _ (Nat.two_pow_pos _)]

theorem promote_eq (x : UInt32) :
    canonical true (castBits false x.toBitVec) = (promote x).toBitVec := by
  simp only [promote, ← scale_up]
  exact cast_source false x

theorem demote_eq (x : UInt64) :
    canonical false (castBits true x.toBitVec) = (demote x).toUInt64.toBitVec := by
  simp only [demote, ← scale_down]
  exact cast_source true x

#print axioms promote_eq
#print axioms demote_eq

end LeanExe.X86.Execution.SSE
