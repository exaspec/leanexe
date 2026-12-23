module

public import DirectX86.SseFlip
public import DirectX86.SseProduct

@[expose] public section

namespace LeanExe.X86.Execution.SSE
open _root_.X86 _root_.X86.Insn _root_.X86.Demo

set_option maxRecDepth 12000

variable {w : Bool} {x y : Value w} {m n r : Nat} {s : Bool}

def operand : (w : Bool) → Raw w → Value w
  | false, x => (x : UInt32).toBitVec
  | true, x => (x : UInt64).toBitVec

def nanRaw : (w : Bool) → Raw w
  | false => Wasm.IEEE32.canonicalNaN
  | true => Wasm.IEEE64.canonicalNaN

def signRaw : (w : Bool) → Bool → Raw w
  | false => Wasm.IEEE32.signMask
  | true => Wasm.IEEE64.signMask

def dyadicRaw : (w : Bool) → Bool → Nat → Nat → Raw w
  | false => Wasm.IEEE32.roundDyadicMagnitude
  | true => Wasm.IEEE64.roundDyadicMagnitude

def ratioRaw : (w : Bool) → Bool → Nat → Nat → Raw w
  | false => Wasm.IEEE32.roundRationalMagnitude
  | true => Wasm.IEEE64.roundRationalMagnitude

theorem operand_repr (w : Bool) (a : Raw w) : repr w a = bits (operand w a) := by
  cases w
  · apply BitVec.eq_of_toNat_eq
    change (a : UInt32).toUInt64.toNat = BitVec.toNat (a.toBitVec.setWidth 64)
    simp
    change a.toNat = a.toNat % 2^64
    exact (Nat.mod_eq_of_lt (Nat.lt_trans a.toNat_lt (by decide))).symm
  · exact (BitVec.setWidth_eq _).symm

theorem repr_nan (w : Bool) : repr w (nanRaw w) = (nanWord w).toBitVec := by
  cases w <;> rfl

theorem repr_sign (w s : Bool) : repr w (signRaw w s) = packed w s 0 := by
  cases w <;> cases s <;> rfl

theorem repr_dyadic (w s : Bool) (m n : Nat) :
    repr w (dyadicRaw w s m n) = ratio w s m (2^n) := by
  cases w
  · exact dyadic32 s m n
  · exact dyadic64 s m n

theorem repr_ratio (w s : Bool) (m : Nat) (hn : 0 < n) :
    repr w (ratioRaw w s m n) = ratio w s m n := by
  cases w
  · exact divide32 s m hn
  · exact divide64 s m hn

def addRaw (w : Bool) (a b : Raw w) : Raw w :=
  let x := operand w a
  let y := operand w b
  if nan x || nan y then nanRaw w
  else if infinite x then
    if infinite y && negative x != negative y then nanRaw w else a
  else if infinite y then b
  else
    let z := scaled x + scaled y
    if z == 0 then
      if negative x && negative y then signRaw w true else signRaw w false
    else integerRaw w (z < 0) z.natAbs

theorem repr_add (w : Bool) (a b : Raw w) :
    result .add (operand w a) (operand w b) = repr w (addRaw w a b) := by
  rw [result_add]
  simp only [plus,addRaw,apply_ite (repr w),repr_nan,integer_correct,repr_sign]
  rw [operand_repr w a,operand_repr w b]
  cases negative (operand w a) && negative (operand w b) <;> rfl

def mulRaw (w : Bool) (a b : Raw w) : Raw w :=
  let x := operand w a
  let y := operand w b
  if nan x || nan y then nanRaw w
  else
    let s := negative x != negative y
    if infinite x then
      if magnitude y == 0 then nanRaw w else infRaw w s
    else if infinite y then
      if magnitude x == 0 then nanRaw w else infRaw w s
    else if magnitude x == 0 || magnitude y == 0 then signRaw w s
    else dyadicRaw w s (magnitude x * magnitude y) (scale w)

theorem repr_mul (w : Bool) (a b : Raw w) :
    result .mul (operand w a) (operand w b) = repr w (mulRaw w a b) := by
  rw [result_mul]
  simp only [product,mulRaw,apply_ite (repr w),repr_nan,raw_inf,repr_sign,repr_dyadic]

def divRaw (w : Bool) (a b : Raw w) : Raw w :=
  let x := operand w a
  let y := operand w b
  if nan x || nan y then nanRaw w
  else
    let s := negative x != negative y
    if infinite x then
      if infinite y then nanRaw w else infRaw w s
    else if infinite y then signRaw w s
    else if magnitude y == 0 then
      if magnitude x == 0 then nanRaw w else infRaw w s
    else if magnitude x == 0 then signRaw w s
    else ratioRaw w s (magnitude x * 2 ^ scale w) (magnitude y)

theorem repr_div (w : Bool) (a b : Raw w) :
    result .div (operand w a) (operand w b) = repr w (divRaw w a b) := by
  rw [result_div]
  simp only [quotient,divRaw,apply_ite (repr w),repr_nan,raw_inf,repr_sign]
  by_cases zero : magnitude (operand w b) = 0
  · simp only [zero,beq_self_eq_true,↓reduceIte]
  · rw [repr_ratio _ _ _ (Nat.pos_of_ne_zero zero)]

#print axioms repr_add
#print axioms repr_mul
#print axioms repr_div

end LeanExe.X86.Execution.SSE
